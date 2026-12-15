module

public import SFM.CenterUpdateReset
public import SFM.Movement

/-!
# The probabilities used at a reset

An ordinary law and a retained event give all of the signed means and
pair distances. The tests use joint probabilities, including on pairs
of zero conditional distance. Marginalizing the two orientations both
explains the unmarked comparison and controls the age of a retained pair.
-/

@[expose] public section
namespace SFM.CenterUpdate

open Finset Layers Movement Resample
open scoped Classical
noncomputable section

variable {α Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

structure Visit (α Ω : Type*) [Fintype Ω] where
  law : Law Ω
  X : α → Ω → Bool
  G : Ω → Prop
  mass : 1 / 2 ≤ prob law.p G

namespace Visit
variable (v : Visit α Ω)

def z := prob v.law.p v.G
def p (i : α) := bit (v.X i) v.law.p
def q (i : α) := center v.G (v.X i) v.law.p
def d (i j : α) := gap (fun _ => True) (v.X i) (v.X j) v.law.p
def g (i j : α) := gap v.G (v.X i) (v.X j) v.law.p
def raw (i j : α) := v.g i j / v.z
def joint (i j : α) (o : Bool) := prob v.law.p (oriented v.G (v.X i) (v.X j) o)
def lost (i j : α) := v.d i j - v.g i j

theorem zpos : 0 < v.z := lt_of_lt_of_le (by norm_num) v.mass
theorem zle : v.z ≤ 1 := prob_le_one v.law.nonneg v.law.total _
theorem p_range (i : α) : 0 ≤ v.p i ∧ v.p i ≤ 1 :=
  ⟨prob_nonneg v.law.nonneg _, prob_le_one v.law.nonneg v.law.total _⟩
theorem q_range (i : α) : 0 ≤ v.q i ∧ v.q i ≤ 1 := center_bounds _ _ v.law.nonneg

theorem joint_nonneg (i j : α) (o : Bool) : 0 ≤ v.joint i j o :=
  prob_nonneg v.law.nonneg _

theorem mul_gap (i j : α) : v.z * v.raw i j = v.g i j := mul_div_cancel₀ _ v.zpos.ne'

theorem raw_nn (i j : α) : 0 ≤ v.raw i j :=
  div_nonneg (gap_nonneg _ _ _ v.law.nonneg) v.zpos.le

theorem raw_le (i j : α) : v.raw i j ≤ 1 := by
  rw [raw, div_le_one v.zpos, g, gap_eq]
  exact prob_mono v.law.nonneg (fun _ h => h.1)

theorem g_le_raw (i j : α) : v.g i j ≤ v.raw i j := by
  rw [← v.mul_gap i j]
  exact mul_le_of_le_one_left (v.raw_nn i j) v.zle

theorem d_le (i j : α) : v.d i j ≤ 1 := by
  rw [d, gap_eq]
  exact prob_le_one v.law.nonneg v.law.total _

theorem g_le_d (i j : α) : v.g i j ≤ v.d i j := by
  rw [g, d, gap_eq, gap_eq]
  exact prob_mono v.law.nonneg fun _ h => ⟨trivial, h.2⟩

theorem d_le_g (i j : α) : v.d i j ≤ v.g i j + (1 - v.z) :=
  gap_le_joint v.law _ _ _

theorem joint_diff (i j : α) :
    v.z * (v.q i - v.q j) = v.joint i j true - v.joint i j false := by
  unfold z q
  rw [mul_sub, mass_center _ _ v.law.nonneg, mass_center _ _ v.law.nonneg,
    ← contrast_eq]
  rfl

theorem q_gap (i j : α) : |v.q i - v.q j| ≤ v.raw i j := by
  apply le_of_mul_le_mul_left _ v.zpos
  rw [v.mul_gap, ← abs_of_pos v.zpos, ← abs_mul, v.joint_diff]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (v.joint_nonneg i j true), abs_of_nonneg (v.joint_nonneg i j false)]
  exact le_rfl

theorem p_gap (i j : α) : |v.p i - v.p j| ≤ v.d i j := by
  have h := contrast_eq (fun _ : Ω => True) (v.X i) (v.X j) v.law.p
  simp only [ones, true_and] at h
  unfold p bit
  rw [← h]
  unfold contrast d gap
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (prob_nonneg v.law.nonneg _),
    abs_of_nonneg (prob_nonneg v.law.nonneg _)])

theorem rejected_contrast (i j : α) :
    |(v.p i - v.p j) - v.z * (v.q i - v.q j)| ≤ v.lost i j := by
  have h := contrast_eq (fun _ : Ω => True) (v.X i) (v.X j) v.law.p
  simp only [ones, true_and] at h
  rw [v.joint_diff]
  unfold p bit
  rw [← h]
  have hl (o : Bool) : 0 ≤ prob v.law.p (oriented (fun _ => True) (v.X i) (v.X j) o)
      - v.joint i j o :=
    sub_nonneg.mpr (prob_mono v.law.nonneg fun _ hh => ⟨trivial, hh.2⟩)
  unfold contrast
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans_eq ?_
  rw [abs_of_nonneg (hl true), abs_of_nonneg (hl false)]
  unfold lost d g gap joint
  ring

theorem gaps_pseudo (F : Ω → Prop) :
    IsPseudometric (fun i j => gap F (v.X i) (v.X j) v.law.p) := by
  simp only [gap_eq]
  constructor
  · intro i
    simp [prob, flag]
  · intro i j
    unfold prob
    exact sum_congr rfl (fun a _ => by cases hi : v.X i a <;> cases hj : v.X j a <;>
      simp [flag, hi, hj])
  · intro i j k
    unfold prob
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro a _
    by_cases h : F a <;> cases hi : v.X i a <;> cases hj : v.X j a <;> cases hk : v.X k a <;>
      simp [flag, h, hi, hj, hk, v.law.nonneg]

theorem d_pseudo : IsPseudometric v.d := v.gaps_pseudo (fun _ => True)

theorem raw_pseudo : IsPseudometric v.raw where
  self i := by rw [raw, show v.g i i = 0 from (v.gaps_pseudo _).self _, zero_div]
  symm i j := by rw [raw, raw, show v.g i j = v.g j i from (v.gaps_pseudo _).symm _ _]
  triangle i j k := by
    unfold raw
    rw [← add_div]
    exact div_le_div_of_nonneg_right ((v.gaps_pseudo v.G).triangle i j k) v.zpos.le

/-- A snapshot keeps the birth means even after some labels are pinned. -/
def snapshot (u : Visit α Ω') (Z : Finset α) {R : ℝ} (hR : 1 - v.z ≤ R) : Snapshot α where
  birth := u.p
  ordinary := v.p
  retained := v.q
  marked := Z
  R := R
  R_nn := (sub_nonneg.mpr v.zle).trans hR
  birth_range := u.p_range
  retained_range := v.q_range
  changed i := (center_error v.G (v.X i) v.law.nonneg v.law.total).trans hR

/-- The known two bit values are useful even when all regular labels
have been identified. -/
structure Ends (lo hi : α) : Prop where
  low : ∀ a, v.X lo a = false
  high : ∀ a, v.X hi a = true

theorem Ends.ordinary {v : Visit α Ω} {lo hi : α} (h : v.Ends lo hi) :
    v.p lo = 0 ∧ v.p hi = 1 := by
  simp [p, bit, prob, flag, h.low, h.high, v.law.total]

theorem Ends.retained {v : Visit α Ω} {lo hi : α} (h : v.Ends lo hi) :
    v.q lo = 0 ∧ v.q hi = 1 := by
  have hn : prob v.law.p v.G ≠ 0 := v.zpos.ne'
  simp [q, center, ones, h.low, h.high, hn]
  simp [prob, flag]

theorem Ends.ordinary_edges {v : Visit α Ω} {lo hi : α} (h : v.Ends lo hi) (i : α) :
    v.d i lo = v.p i ∧ v.d i hi = 1 - v.p i := by
  simp only [d, gap_eq, p, bit, prob, h.low, h.high, true_and]
  constructor
  · exact sum_congr rfl fun a _ => by cases ha : v.X i a <;> simp [flag, ha]
  · rw [← v.law.total, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by cases ha : v.X i a <;> simp [flag, ha]

theorem Ends.retained_edges {v : Visit α Ω} {lo hi : α} (h : v.Ends lo hi) (i : α) :
    v.raw i lo = v.q i ∧ v.raw i hi = 1 - v.q i := by
  constructor
  · rw [raw, q, center, g, gap_eq]
    unfold z ones prob
    congr 1
    exact sum_congr rfl fun a _ => by cases ha : v.X i a <;> simp [flag, ha, h.low]
  · rw [raw, q, center, g, gap_eq, z, ← div_self (show prob v.law.p v.G ≠ 0 from v.zpos.ne'),
      ← sub_div]
    unfold ones prob
    congr 1
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by
      by_cases hg : v.G a <;> cases ha : v.X i a <;> simp [flag, hg, ha, h.high]

end Visit
end
end SFM.CenterUpdate
