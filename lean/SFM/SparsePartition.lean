module
public import SFM.FoldsWindow
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Positivity

/-!
# Accounting across the window families of one field

Grid cells are charged exactly once at each retained fold. Thus the
total error can be analyzed directly on the full table, even when
the sampler needs two parity classes to keep enlargements disjoint.
No factor for the number of windows enters the error.
-/

@[expose] public section
namespace SFM.Sparse
open Finset Widths Lovasz
open scoped Classical
noncomputable section

variable {ι H : Type*} {W : H → Type*} {q : ι → ℝ} {φ : ℕ → ι → ℝ}
  {n : ℕ} {ε : ℝ}

/-- A family has a single fold index, while different families may
belong to the same fold. The smallest grid point has zero width and
does not need a covering window. -/
structure Survey (n : ℕ) (q : ι → ℝ) (φ : ℕ → ι → ℝ) (ε : ℝ)
    (H : Type*) (W : H → Type*) where
  fold : H → ℕ
  retained : ∀ i, fold i < n
  grid : ℕ → Finset ℝ
  levels : ∀ k < n, Folds.Grid (grid k) q (φ k)
  lo : ∀ i, W i → ℝ
  hi : ∀ i, W i → ℝ
  radius : H → ℝ
  strips : ∀ i, W i → List (ℝ × ℝ)
  window : ∀ i w, Folds.Window (grid (fold i)) q (φ (fold i)) (radius i)
    ε (lo i w) (hi i w) (strips i w)
  cover : ∀ k < n, ∀ y ∈ grid k, levelGap (grid k) y ≠ 0 →
    ∃! t : Σ i, W i, fold t.1 = k ∧ lo t.1 t.2 < y ∧ y ≤ hi t.1 t.2

namespace Survey

variable (P : Survey n q φ ε H W)

def part (F : ℕ → ℝ → ℝ) (i : H) (w : W i) :=
  Folds.sweep (P.grid (P.fold i)) (P.lo i w) (P.hi i w) (F (P.fold i))

variable [Fintype H] [∀ i, Fintype (W i)]

theorem whole (F : ℕ → ℝ → ℝ) :
    (∑ i, ∑ w, P.part F i w) =
      ∑ k ∈ range n, ∑ y ∈ P.grid k, levelGap (P.grid k) y * F k y := by
  let cells := (univ : Finset H).sigma (fun i => (univ : Finset (W i)))
  let inWindow (t : Σ i, W i) (k : ℕ) (y : ℝ) :=
    P.fold t.1 = k ∧ P.lo t.1 t.2 < y ∧ y ≤ P.hi t.1 t.2
  let g (t : Σ i, W i) (k : ℕ) (y : ℝ) :=
    if inWindow t k y then levelGap (P.grid k) y * F k y else 0
  have hrow (t : Σ i, W i) :
      P.part F t.1 t.2 = ∑ k ∈ range n, ∑ y ∈ P.grid k, g t k y := by
    rw [sum_eq_single_of_mem (P.fold t.1) (mem_range.mpr (P.retained t.1)) ?_]
    · rw [part, Folds.sweep, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      simp only [g, inWindow, true_and]
    · intro k _ hne
      exact sum_eq_zero fun y _ => ite_eq_right fun h => hne h.1.symm
  have hcol (k : ℕ) (hk : k ∈ range n) (y : ℝ) (hy : y ∈ P.grid k) :
      ∑ t ∈ cells, g t k y = levelGap (P.grid k) y * F k y := by
    by_cases h0 : levelGap (P.grid k) y = 0
    · simp [g,h0]
    obtain ⟨t, ht, hu⟩ := P.cover k (mem_range.mp hk) y hy h0
    rw [sum_eq_single_of_mem t (by simp [cells]) ?_]
    · exact ite_eq_left ht
    · intro j _ hne
      exact ite_eq_right fun h => hne (hu j h)
  rw [sum_sigma' univ (fun i => (univ : Finset (W i))) (P.part F)]
  change ∑ t ∈ cells, P.part F t.1 t.2 = _
  simp_rw [hrow]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y hy => hcol k hk y hy

variable [Fintype ι] [DecidableEq ι]
  {f : Finset ι → ℝ} {g : ι → ℝ}

def bill (f : Finset ι → ℝ) (i : H) (w : W i) :=
  Folds.tally (P.strips i w) (Folds.measured f q (φ (P.fold i)))

def profile (f : Finset ι → ℝ) (i : H) (w : W i) :=
  P.part (fun k => Folds.profile f q (φ k)) i w

def energy (f : Finset ι → ℝ) (g : ι → ℝ) (i : H) (w : W i) :=
  P.part (fun k => Folds.energy f g q (φ k)) i w

omit [Fintype H] [∀ i, Fintype (W i)] in
theorem local_bounds (hf : IsSubmodular f) (he : f ∅ = 0)
    (hg : IsBase f g) (hq : lovasz f q = ∑ i, q i * g i) (hε : 0 ≤ ε)
    (i : H) (w : W i) :
    0 ≤ P.bill f i w ∧ P.bill f i w ≤ P.profile f i w ∧
    P.profile f i w - P.bill f i w ≤ ε * P.energy f g i w := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Folds.window_estimates hf he hg hq
    (P.levels _ (P.retained i)) hε (P.window i w)
  exact ⟨h₁,h₂,h₄.trans (mul_le_mul_of_nonneg_left h₃ hε)⟩

variable {v : ℕ → ι → ℝ}

theorem recover (he : f ∅ = 0)
    (hc : ∀ k < n, Folds.Recenter (v k) (φ k))
    (hn : ∀ k < n, v (k+1) = Folds.magnitude (φ k)) :
    (∑ i, ∑ w, P.profile f i w) = centeredWidth f q (v 0) - centeredWidth f q (v n) := by
  unfold profile
  rw [P.whole]
  exact Folds.fold_sum he q n v φ P.grid hc hn P.levels

theorem budget (hf : IsSubmodular f) (he : f ∅ = 0)
    (hg : IsBase f g) (hq : lovasz f q = ∑ i, q i * g i)
    (hc : ∀ k < n, Folds.Recenter (v k) (φ k))
    (hn : ∀ k < n, v (k+1) = Folds.magnitude (φ k)) :
    (∑ i, ∑ w, P.energy f g i w) ≤ (n:ℝ) * centeredWidth f q (v 0) := by
  unfold energy
  rw [P.whole]
  have h1 (k : ℕ) (hk : k ∈ range n) :
      ∑ y ∈ P.grid k, levelGap (P.grid k) y * Folds.energy f g q (φ k) y ≤
        centeredWidth f q (v 0) := by
    have hk' := mem_range.mp hk
    have h := (P.levels k hk').nonempty
    let a := (P.grid k).min' h - 1
    let b := (P.grid k).max' h
    obtain ⟨hl,hr⟩ := Folds.fold_local hf he hg hq k v φ
      (fun j hj => hc j (hj.trans_lt hk')) (fun j hj => hn j (hj.trans hk'))
      (P.levels k hk') a b
    rw [Folds.sweep, filter_true_of_mem (fun y hy => show a < y ∧ y ≤ b from
      ⟨(sub_lt_self _ zero_lt_one).trans_le (min'_le _ _ hy), le_max' _ _ hy⟩)] at hl
    exact hl.trans hr
  apply (sum_le_sum h1).trans
  rw [sum_const, card_range, nsmul_eq_mul]

end Survey
end
end SFM.Sparse
