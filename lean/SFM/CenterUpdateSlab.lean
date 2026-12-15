module

public import SFM.CenterUpdateMovement
public import SFM.SlabSlack
public import SFM.Budget

/-!
# Unexposed slabs

Bounds on the actual ordinary probabilities supplied to the slab probe,
and on the retained probabilities used in the price estimate. The former
are joint probabilities and are not divided by the survival mass.
-/

@[expose] public section
namespace SFM.CenterUpdate
open Finset
open scoped Classical
noncomputable section

namespace Visit

variable {α Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
variable (u : Visit α Ω') (v : Visit α Ω) (Z : Finset α) {b ξ τ : ℝ}

theorem balanced (i j : α) (hc : |v.q i - v.q j| ≤ v.raw i j / 2) :
    ∀ o, v.g i j / 4 ≤ v.joint i j o := by
  have hs : v.g i j = v.joint i j true + v.joint i j false := rfl
  have ht := mul_le_mul_of_nonneg_left hc v.zpos.le
  rw [← abs_of_pos v.zpos, ← abs_mul, v.joint_diff, abs_of_pos v.zpos,
    ← mul_div_assoc, v.mul_gap] at ht
  obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp ht
  rintro (_|_) <;> linarith only [h₁, h₂, hs]

/-- A separated pair in the same unexposed slab satisfies the two
numerical hypotheses of the cell experiment for **either** orientation. -/
theorem slab_pair (h : u.Fresh v ξ) (hξ : ξ ≤ 1 / 10) (hr : 1 - v.z ≤ b)
    (hb : b ≤ 1 / 100) (hm : u.Off v Z b) {i j : α} (hi : i ∉ Z) (hj : j ∉ Z)
    (hi₀ : u.p i ≠ 0) (hi₁ : u.p i ≠ 1) (hj₀ : u.p j ≠ 0) (hj₁ : u.p j ≠ 1)
    (hd : τ ≤ u.d i j) (hp : |u.p i - u.p j| ≤ τ / 10) :
    τ / 2 * v.z ≤ v.g i j ∧ ∀ o, v.g i j / 4 ≤ v.joint i j o := by
  have hlo := (u.off_gap v Z h hξ hr hb hm hi hj).1
  have hn := u.d_pseudo.nonneg i j
  constructor
  · rw [← v.mul_gap, mul_comm v.z]
    exact mul_le_mul_of_nonneg_right (by linarith only [hd, hlo, hn]) v.zpos.le
  · apply v.balanced
    have hc := u.off_contrast v Z h hξ hr hm hi hj hi₀ hi₁ hj₀ hj₁
    rw [sub_sub_sub_comm] at hc
    have hs := abs_sub_le (v.q i - v.q j) (u.p i - u.p j) 0
    rw [sub_zero, sub_zero] at hs
    linarith only [hs, hc, hp, hd, hlo, hn, mul_le_mul_of_nonneg_right hb hn]

/-- The only data about a surviving treated tree needed in the internal
price estimate are its edges at birth and the fact that neither endpoint
has subsequently been marked. -/
theorem treated_edge (h : u.Fresh v ξ) (hξ : ξ ≤ 1 / 10) (hr : 1 - v.z ≤ b)
    (hb : b ≤ 1 / 100) (hm : u.Off v Z b) {i j : α} (hi : i ∉ Z) (hj : j ∉ Z)
    (hd : u.d i j ≤ τ) : v.raw i j ≤ 2 * τ := by
  linarith only [hd, u.d_pseudo.nonneg i j, (u.off_gap v Z h hξ hr hb hm hi hj).2]

/-- Individual residuals in a treated atom. Arbitrary surviving marks
elsewhere do not affect this bound. -/
theorem within (h : u.Fresh v ξ) (hξ : ξ ≤ 1 / 10) (hr : 1 - v.z ≤ b)
    (hm : u.Off v Z b) {i j : α} (hi : i ∉ Z) (hj : j ∉ Z)
    (hi₀ : u.p i ≠ 0) (hi₁ : u.p i ≠ 1) (hj₀ : u.p j ≠ 0) (hj₁ : u.p j ≠ 1)
    {c : α → ℝ} (hc : ∀ i ∉ Z, c i = u.p i) (hd : u.d i j ≤ τ) :
    |(v.q i - c i) - (v.q j - c j)| ≤ 9 * b * τ := by
  rw [hc i hi, hc j hj]
  exact (u.off_contrast v Z h hξ hr hm hi hj hi₀ hi₁ hj₀ hj₁).trans
    (mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) ((sub_nonneg.mpr v.zle).trans hr)))

/-- The two diameters used in the seam and internal estimates. -/
theorem within_scaled (s : Budget.Scale) (h : u.Fresh v ξ) (hξ : ξ ≤ 1 / 10)
    (hr : 1 - v.z ≤ s.p (-960000)) (hm : u.Off v Z (s.p (-960000)))
    {i j : α} (hi : i ∉ Z) (hj : j ∉ Z)
    (hi₀ : u.p i ≠ 0) (hi₁ : u.p i ≠ 1) (hj₀ : u.p j ≠ 0) (hj₁ : u.p j ≠ 1)
    {c : α → ℝ} (hc : ∀ i ∉ Z, c i = u.p i) :
    (u.d i j ≤ s.p (-31648000) →
      |(v.q i - c i) - (v.q j - c j)| ≤ 9 * s.p (-32608000)) ∧
    (u.d i j ≤ 8 * s.p (-31168000) →
      |(v.q i - c i) - (v.q j - c j)| ≤ s.p (-32000704) / 4) := by
  have H := fun {t : ℝ} (ht : u.d i j ≤ t) =>
    u.within v Z h hξ hr hm hi hj hi₀ hi₁ hj₀ hj₁ hc ht
  constructor
  · intro ht
    refine (H ht).trans_eq ?_
    rw [mul_assoc, s.mul]
    rfl
  · intro ht
    refine (H ht).trans ?_
    rw [mul_mul_mul_comm, s.mul]
    have h₁ := s.step_le (show (-32128000 : ℤ) < -32127999 by decide)
    have h₂ := s.step_le (show (-32127999 : ℤ) < -32000704 by decide)
    change 9 * 8 * s.p (-32128000) ≤ s.p (-32000704) / 4
    linarith only [h₁, h₂, s.nn (-32128000)]

end Visit

namespace Treated
open Slab SlabSlack

variable {α ι σ β F J Ω Ω' V : Type*} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β] [Fintype Ω] [Fintype Ω']
  {D : Layout α ι σ} {r : α ↪ β} {s : Scale ι}

/-- The atom ground set can be a quotient of the original birth labels.
Use the retained representative map to compare observed edge readings. -/
theorem edge_control (H : Family D r s F J)
    (u : CenterUpdate.Visit V Ω') (v : CenterUpdate.Visit V Ω)
    (Z : Finset V) (a : α → V) {b ξ k τ : ℝ}
    (h : u.Fresh v ξ) (hξ : ξ ≤ 1 / 10) (hr : 1 - v.z ≤ b)
    (hb : b ≤ 1 / 100) (hm : u.Off v Z b)
    (E : ι → Finset (α × α))
    (ht : ∀ i, (∃ x ∈ D.A i, x ∈ D.treated) →
      Pressure.Spans (D.A i) (E i) ∧ ((E i).card : ℝ) ≤ k ∧
      ∀ e ∈ E i, a e.1 ∉ Z ∧ a e.2 ∉ Z ∧ u.d (a e.1) (a e.2) ≤ τ)
    (he : ∀ i j, H.ν.mean (fun o => Pressure.disagreement (H.V o).X i j) = v.raw (a i) (a j)) :
    H.EdgeControl k τ := by
  refine ⟨E, fun i hi => ?_⟩
  obtain ⟨hs, hc, hb'⟩ := ht i hi
  refine ⟨hs, hc, fun e hE => ?_⟩
  rw [he]
  obtain ⟨hi', hj', hd⟩ := hb' e hE
  exact u.treated_edge v Z h hξ hr hb hm hi' hj' hd

end Treated
end
end SFM.CenterUpdate
