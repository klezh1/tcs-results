module
public import SFM.SparseSeparation
public import SFM.CenterUpdateGeometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Contracting the exterior and constructing sparse coordinates

Contraction uses the full exterior set, including both fixed labels.
Positive and negative deviations from the common exterior value give
two nonnegative sparse coordinates for each clipped trial.
-/

@[expose] public section
namespace SFM.Sparse
open Finset Layers CenterUpdate
noncomputable section

variable {α ι : Type*} {l : α → α → ℝ}

def depth (E : Finset α) (he : E.Nonempty) (l : α → α → ℝ) (i : α) :=
  E.inf' he (l i)

def contract (E : Finset α) (he : E.Nonempty) (l : α → α → ℝ) :=
  shortcut l (depth E he l)

/-- This formula specializes to the individual angular distances in
the update rule, on the full set of labels at birth. -/
theorem contract_piece (G : Geometry α ι) (q : α → ℝ) (u : ι) (i j : α) :
    contract (G.outside u) (G.available u) (edge (G.scaled u) q) i j =
      G.piece q i j (some u) := rfl

variable {E : Finset α} (he : E.Nonempty)

theorem depth_nn (hl : IsPseudometric l) (i : α) : 0 ≤ depth E he l i :=
  le_inf' _ _ fun j _ => hl.nonneg i j

theorem depth_zero (hl : IsPseudometric l) {i : α} (hi : i ∈ E) :
    depth E he l i = 0 :=
  le_antisymm ((inf'_le (l i) hi).trans_eq (hl.self i)) (depth_nn he hl i)

theorem depth_tri (hl : IsPseudometric l) (i j : α) :
    depth E he l i ≤ l i j + depth E he l j := by
  obtain ⟨y, hy, hd⟩ := exists_mem_eq_inf' he (l j)
  unfold depth
  rw [hd]
  exact (inf'_le _ hy).trans (hl.triangle _ _ _)

theorem contract_pseudo (hl : IsPseudometric l) : IsPseudometric (contract E he l) :=
  shortcut_pseudo hl (depth_nn he hl) (depth_tri he hl)

theorem contract_zero (hl : IsPseudometric l) {i j : α} (hi : i ∈ E) (hj : j ∈ E) :
    contract E he l i j = 0 := by
  unfold contract shortcut
  rw [depth_zero he hl hi, depth_zero he hl hj, zero_add, min_eq_right (hl.nonneg i j)]

theorem contract_le (l : α → α → ℝ) (i j : α) : contract E he l i j ≤ l i j :=
  min_le_left _ _

/-- A Lipschitz function constant at the hub descends to the contraction. -/
theorem descend (x : α → ℝ) (hx : ∀ i ∈ E, x i = 0)
    (hl : ∀ i j, |x i - x j| ≤ l i j) (i j : α) : |x i - x j| ≤ contract E he l i j := by
  have hh (k : α) : |x k| ≤ depth E he l k := by
    refine le_inf' _ _ fun u hu => ?_
    simpa only [hx u hu, sub_zero] using hl k u
  exact le_min (hl i j) ((abs_sub _ _).trans (add_le_add (hh i) (hh j)))

theorem depth_compare {l' : α → α → ℝ} {C b : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i j, l i j ≤ C * l' i j + b) (i : α) :
    depth E he l i ≤ C * depth E he l' i + b := by
  obtain ⟨y, hy, hd⟩ := exists_mem_eq_inf' he (l' i)
  exact (inf'_le (l i) hy).trans ((hc _ _).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hd.ge hC) _))

theorem contract_compare {l' : α → α → ℝ} {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hc : ∀ i j, l i j ≤ C * l' i j + b) (i j : α) :
    contract E he l i j ≤ C * contract E he l' i j + 2*b := by
  have hh := depth_compare he hC hc
  unfold contract shortcut
  rcases min_choice (l' i j) (depth E he l' i + depth E he l' j) with h | h <;> rw [h]
  · exact (min_le_left _ _).trans (by linarith only [hc i j, hb])
  · exact (min_le_right _ _).trans (by linarith only [hh i, hh j])

/-- The public sign selects one deviation from the common exterior value. -/
def part (b : Bool) (x z : ℝ) := max 0 (if b then x - z else z - x) / 8

theorem part_range {x z H : ℝ} (hx : 0 ≤ x ∧ x ≤ H) (hz : 0 ≤ z ∧ z ≤ H)
    (b : Bool) : 0 ≤ part b x z ∧ part b x z ≤ H / 8 := by
  have hn := hx.1.trans hx.2
  exact ⟨div_nonneg (le_max_left _ _) (by norm_num),
    div_le_div_of_nonneg_right (max_le hn (by split <;> linarith)) (by norm_num)⟩

theorem part_same (b : Bool) (x : ℝ) : part b x x = 0 := by simp [part]

theorem part_lip (b : Bool) (x y z : ℝ) : |part b x z - part b y z| ≤ |x - y| / 8 := by
  rw [part, part, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  · cases b <;> simp [abs_sub_comm y x]

theorem part_gap (x y z : ℝ) :
    ∃ b, |x - y| / 16 ≤ |part b x z - part b y z| := by
  have hid (u : ℝ) : u - z = 8 * (part true u z - part false u z) := by
    simp only [part, ite_true, Bool.false_eq_true, ite_false]
    simp only [max_def]
    split_ifs <;> linarith
  have he : x - y = 8 * ((part true x z - part true y z) -
      (part false x z - part false y z)) := by linarith only [hid x, hid y]
  have ht := abs_sub (part true x z - part true y z) (part false x z - part false y z)
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  rcases le_total |part true x z - part true y z| |part false x z - part false y z|
    with h | h
  · exact ⟨false, by linarith⟩
  · exact ⟨true, by linarith⟩

abbrev RawSlot (n : ℕ) := Slot n × Bool

variable [Fintype α] [DecidableEq α]

/-- Separation before the small perturbation used at a reset. -/
theorem raw (hl : IsPseudometric l) {H : ℝ} (hH : 0 < H) :
    ∃ x : RawSlot (Fintype.card α) → α → ℝ,
      (∀ t i, 0 ≤ x t i ∧ x t i ≤ H / 8) ∧
      (∀ t i, i ∈ E → x t i = 0) ∧
      (∀ t i j, |x t i - x t j| ≤ contract E he l i j / 8) ∧
      ∀ i j, H/2 ≤ contract E he l i j → ∃ t,
        H / (256 * (levels (Fintype.card α) : ℝ)) ≤ |x t i - x t j| := by
  obtain ⟨z, hz⟩ := show ∃ z, z ∈ E from he
  have hm := contract_pseudo he hl
  have hg : Anchor.Geometry univ (contract E he l) :=
    ⟨⟨z,mem_univ _⟩, fun i _ => hm.self i, fun i _ j _ => hm.symm i j,
      fun i _ j _ k _ => hm.triangle i j k⟩
  obtain ⟨v, hv, hv', hgap⟩ := clipped hg hH
  refine ⟨fun t i => part t.2 (v t.1 i) (v t.1 z),
    fun t i => part_range (hv _ i) (hv _ z) _, ?_, ?_, ?_⟩
  · intro t i hi
    have heq := hv' t.1 i z
    rw [contract_zero he hl hi hz, abs_nonpos_iff, sub_eq_zero] at heq
    simp only [heq, part_same]
  · exact fun t i j => (part_lip _ _ _ _).trans
      (div_le_div_of_nonneg_right (hv' _ i j) (by norm_num))
  · intro i j hh
    obtain ⟨u, hu⟩ := hgap i j hh
    obtain ⟨b, hb⟩ := part_gap (v u i) (v u j) (v u z)
    refine ⟨(u,b), le_trans ?_ hb⟩
    apply le_trans _ (div_le_div_of_nonneg_right hu (by norm_num : (0 : ℝ) ≤ 16))
    rw [div_div, show (16 : ℝ) * (levels (Fintype.card α) : ℝ) * 16 =
        256 * (levels (Fintype.card α) : ℝ) by ring]

end
end SFM.Sparse
