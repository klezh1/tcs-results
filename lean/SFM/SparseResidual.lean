module
public import SFM.SparseRegion

/-!
# Energy of the actual strip masks

Both residuals are evaluated in a normalized local minor, using
a base maximizing at the restricted center. The original strip
mass is no larger than their sum on every individual strip.
The mean over a uniform point in the window, multiplied by the
period, is at most the restricted original field width.
-/

@[expose] public section
namespace SFM.Sparse.Parity
open Finset BaseField Folds Widths SignBase
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q ψ : ι → ℝ}
  {g : ι → ℝ} {f : Finset ι → ℝ}

theorem measured_charge (hg : IsBase f g) (a t : ℝ) :
    Folds.measured f q ψ a t ≤ charge f g q ψ a t := by
  rw [Folds.measured, ← gap_residual f g, gap, charge]
  exact (sub_le_self _ (residual_nonneg hg _)).trans (sub_le_self _ (residual_nonneg hg _))

namespace Plan
variable {K m k : ℕ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {D : Finset ι} {φ : ℕ → ι → ℝ} {ζ δ : ℝ}
  (P : Plan q φ K m h R ζ D δ k) (i : Families K) (u : Rows m)
  {y : Region (R i.1) i.2 u q → ℝ}

theorem local_mass (f : Finset ι → ℝ) (j : P.Ticket i u) :
    let e := labels (R i.1) i.2 u q
    let f' := restricted (R i.1) i.2 u q f
    let z := (P.strips i u).get j
    Folds.measured f' (q ∘ e) (φ i.1 ∘ e) z.1 z.2 = P.mass i u f j := by
  obtain ⟨ha,hb,_⟩ := window_strip (P.valid i u) (List.get_mem _ j)
  have ht := P.size_pos i u j
  exact mass_local (P.deck.bands _ i.1.isLt).bound ha (sub_pos.mp ht) hb f

def residuals (f : Finset ι → ℝ) (y : Region (R i.1) i.2 u q → ℝ) (j : P.Ticket i u) :=
  let e := labels (R i.1) i.2 u q
  let z := (P.strips i u).get j
  charge (restricted (R i.1) i.2 u q f) y (q ∘ e) (φ i.1 ∘ e) z.1 z.2

theorem mass_le_residuals (hy : IsBase (restricted (R i.1) i.2 u q f) y)
    (j : P.Ticket i u) :
    P.mass i u f j ≤ P.residuals i u f y j := by
  rw [← P.local_mass]
  exact measured_charge hy _ _

theorem residuals_mean (hf : IsSubmodular f)
    (hy : IsBase (restricted (R i.1) i.2 u q f) y)
    (hq : lovasz (restricted (R i.1) i.2 u q f) (q ∘ labels (R i.1) i.2 u q) =
      ∑ x, (q ∘ labels (R i.1) i.2 u q) x * y x)
    (v : ℕ → ι → ℝ) (hc : ∀ j ≤ i.1.val, Recenter (v j) (φ j))
    (hn : ∀ j < i.1.val, v (j+1) = magnitude (φ j)) (hδ : 0 ≤ δ) :
    (P.law i u).mean (fun j => R i.1 * P.residuals i u f y j) ≤
      centeredWidth (restricted (R i.1) i.2 u q f) (q ∘ labels (R i.1) i.2 u q)
        (v 0 ∘ labels (R i.1) i.2 u q) := by
  let e := labels (R i.1) i.2 u q
  have he := minor_empty e f (before (R i.1) i.2 u q)
  have hd := minor_submodular e hf (before (R i.1) i.2 u q)
  have eg := (P.deck.bands _ i.1.isLt).grid
  have grid : Folds.Grid (points m (h i.1) (R i.1) ζ) (q ∘ e) (φ i.1 ∘ e) :=
    ⟨eg.nonempty,fun a => eg.plus (e a),fun a => eg.minus (e a)⟩
  have hc' (j : ℕ) (hj : j ≤ i.1.val) : Recenter (v j ∘ e) (φ j ∘ e) := by
    obtain ⟨a,ha⟩ := hc j hj
    refine ⟨a,?_⟩
    rcases ha with ha | ha
    · rw [ha]; exact .inl rfl
    · rw [ha]; exact .inr rfl
  have hn' (j : ℕ) (hj : j < i.1.val) :
      v (j+1) ∘ e = magnitude (φ j ∘ e) := by rw [hn j hj]; rfl
  have h' := (sparse_window hd he hy hq i.1.val (fun j => v j ∘ e)
    (fun j => φ j ∘ e) hc' hn' grid hδ (window_map (P.valid i u) e)).2.2.2
  rw [Repair.tally_eq_sum] at h'
  refine le_trans (le_of_eq ?_) h'
  refine sum_congr rfl fun j _ => ?_
  change P.size i u j / R i.1 * (R i.1 * P.residuals i u f y j) = _
  rw [← mul_assoc, div_mul_cancel₀ _ (P.deck.bands _ i.1.isLt).positive.ne']
  rfl

end Plan
end
end SFM.Sparse.Parity
