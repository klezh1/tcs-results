module

public import SFM.BaseFieldProfile
public import SFM.BaseFieldOpposite
import Mathlib.Tactic.Positivity

/-!
# Splitting a primary integral into measured windows

Thresholds are evaluated at the right endpoint of every mesh interval.
Thus an endpoint exactly at a multiple of the height belongs to the
preceding cell. The family assignment and the omitted sublist are public
and can be chosen after evaluating the profiles.
-/

@[expose] public section
namespace SFM.BaseField.Windows
open Finset Widths Folds
noncomputable section

variable {α H : Type} [Fintype α] [DecidableEq α]
  {N n : ℕ} {h t ζ ε A : ℝ} {μ : α → α → ℝ} {f : Finset α → ℝ}

def cell (h t : ℝ) : ℤ := ⌈t / h⌉ - 1

def cells (h : ℝ) (R : Finset ℝ) := R.image (cell h)

def lo (h : ℝ) (i : ℤ) : ℝ := i * h

def hi (h : ℝ) (i : ℤ) : ℝ := ((i : ℝ) + 1) * h

theorem cell_iff (hh : 0 < h) (i : ℤ) :
    cell h t = i ↔ lo h i < t ∧ t ≤ hi h i := by
  rw [cell, sub_eq_iff_eq_add, Int.ceil_eq_iff, Int.cast_add, Int.cast_one,
    add_sub_cancel_right, lt_div_iff₀ hh, div_le_iff₀ hh]
  rfl

theorem sweep_split (hh : 0 < h) (R : Finset ℝ) (g : ℝ → ℝ) :
    (∑ i : ↥(cells h R), sweep R (lo h i) (hi h i) g) =
      ∑ t ∈ R, levelGap R t * g t := by
  have hl : ∀ y ∈ R, cell h y ∈ cells h R := fun y hy => mem_image_of_mem _ hy
  rw [sum_coe_sort _ (fun i => sweep R (lo h i) (hi h i) g),
    ← sum_fiberwise_of_maps_to hl]
  exact sum_congr rfl fun i _ => by simp only [sweep, cell_iff hh]

theorem sweep_nonneg (hf : IsSubmodular f) (q φ : α → ℝ) (R : Finset ℝ) (l u : ℝ) :
    0 ≤ sweep R l u (profile f q φ) :=
  sum_nonneg fun _ _ => mul_nonneg (levelGap_nonneg _ _) (gap_nonneg hf _ _)

abbrev Grids (N n : ℕ) := Fin (n+1) → RampSlot N → ℕ → Finset ℝ

abbrev Direction (N n : ℕ) := Σ j : Fin (n+1), RampSlot N × Fin (j.val+1)

def grid (R : Grids N n) (d : Direction N n) := R d.1 d.2.1 d.2.2.val

def height (ζ : ℝ) (d : Direction N n) := 2 * span ζ (d.1.val - d.2.2.val)

theorem height_pos (hz : 0 < ζ) (d : Direction N n) : 0 < height ζ d :=
  mul_pos zero_lt_two (span_pos hz _)

abbrev Index (ζ : ℝ) (R : Grids N n) := Σ d : Direction N n, ↥(cells (height ζ d) (grid R d))

def tilt (S : Bank μ A ζ n) (ε : ℝ) (d : Direction (Fintype.card α) n) :=
  angle ε ζ d.1.val ((S d.1).raw d.2.1) d.2.2.val

omit [DecidableEq α] in
theorem tilt_bound (S : Bank μ A ζ n) (he : 0 ≤ ε) (he' : ε < 1) (hz : 0 < ζ)
    (d : Direction (Fintype.card α) n) (i : α) :
    |tilt S ε d i| ≤ height ζ d / 4 := by
  obtain ⟨h,h'⟩ := (S d.1).raw_range (span_pos hz d.1.val).le d.2.1 i
  unfold tilt angle height
  linarith only [offset_abs he he' hz h h' (Nat.le_of_lt_succ d.2.2.isLt)]

def mass (S : Bank μ A ζ n) (ε : ℝ) (q : α → ℝ)
    (R : Grids (Fintype.card α) n) (f : Finset α → ℝ) (x : Index ζ R) :=
  sweep (grid R x.1) (lo (height ζ x.1) x.2) (hi (height ζ x.1) x.2)
    (profile f q (tilt S ε x.1))

theorem mass_nonneg (S : Bank μ A ζ n) (ε : ℝ) (q : α → ℝ)
    (R : Grids (Fintype.card α) n) (hf : IsSubmodular f) (x : Index ζ R) :
    0 ≤ mass S ε q R f x := sweep_nonneg hf _ _ _ _ _

theorem total (S : Bank μ A ζ n) (q : α → ℝ)
    (he : 0 ≤ ε) (he' : ε < 1) (hz : 0 < ζ) (hf : f ∅ = 0)
    (R : Grids (Fintype.card α) n)
    (hg : ∀ d, Grid (grid R d) q (tilt S ε d)) :
    (∑ z, centeredWidth f q (primaryMap S ε q z)) = ∑ x, mass S ε q R f x := by
  have hg' : ∀ j z k, k ≤ j.val → Grid (R j z k) q (angle ε ζ j.val ((S j).raw z) k) :=
    fun j z k hk => hg ⟨j,z,⟨k,Nat.lt_succ_of_le hk⟩⟩
  rw [primary_width S q he he' hz hf R hg', Fintype.sum_sigma, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ t ∈ R j z k,
    levelGap (R j z k) t * profile f q (angle ε ζ j.val ((S j).raw z) k) t)]
  refine sum_congr rfl fun k _ => ?_
  let d : Direction (Fintype.card α) n := ⟨j,z,k⟩
  exact (sweep_split (height_pos hz d) (grid R d) (profile f q (tilt S ε d))).symm

theorem primary_split [Fintype H] [DecidableEq H] (S : Bank μ A ζ n) (q : α → ℝ)
    (he : 0 ≤ ε) (he' : ε < 1) (hz : 0 < ζ) (hf : f ∅ = 0)
    (R : Grids (Fintype.card α) n)
    (hg : ∀ d, Grid (grid R d) q (tilt S ε d))
    (classify : Index ζ R → Option H) :
    (∑ z, centeredWidth f q (primaryMap S ε q z)) =
      (∑ i, ∑ x : {w // classify w = some i}, mass S ε q R f x) +
        ∑ x : {w // classify w = none}, mass S ε q R f x := by
  rw [total S q he he' hz hf R hg, ← Fintype.sum_fiberwise classify, Fintype.sum_option, add_comm]

end
end SFM.BaseField.Windows
