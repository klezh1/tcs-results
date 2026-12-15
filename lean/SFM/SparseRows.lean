module
public import SFM.SparseEnergy
public import SFM.SparseTile

/-!
# Local budgets for one recorded sparse direction

The fresh list contains all coordinates at the chosen support and a
zero coordinate. The old list contains the base and auxiliary fields.
Disjoint consecutive enlargements charge each list at most once in
each family. The residuals of the actual masks come from the active
coordinate in the fresh list.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField Widths Lovasz SignBase SlabSlack Parity
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {q : ι → ℝ} {m : ℕ} {R : ℝ} {p : Fin 2} {u : Rows m} {f : Finset ι → ℝ}

namespace Parity
variable {Y Z : Type*} [Fintype Y] [Fintype Z]

def rowWidth (R : ℝ) (p : Fin 2) (u : Rows m) (q : ι → ℝ) (f : Finset ι → ℝ)
    (z : Z → ι → ℝ) :=
  ∑ k, centeredWidth (restricted R p u q f) (q ∘ labels R p u q) (z k ∘ labels R p u q)

def budget (R : ℝ) (p : Fin 2) (u : Rows m) (q : ι → ℝ) (f : Finset ι → ℝ)
    (y : Y → ι → ℝ) (z : Z → ι → ℝ) :=
  rowWidth R p u q f y + rowWidth R p u q f z

theorem width_nn (R : ℝ) (p : Fin 2) (u : Rows m) (q : ι → ℝ)
    (hf : IsSubmodular f) (z : Z → ι → ℝ) : 0 ≤ rowWidth R p u q f z :=
  sum_nonneg fun _ _ => width_nonneg (minor_submodular _ hf _) (minor_empty _ _ _) _ _

theorem one_le_budget (R : ℝ) (p : Fin 2) (u : Rows m) (q : ι → ℝ)
    (hf : IsSubmodular f) (y : Y → ι → ℝ) (z : Z → ι → ℝ) (k : Y) :
    centeredWidth (restricted R p u q f) (q ∘ labels R p u q) (y k ∘ labels R p u q) ≤
      budget R p u q f y z := by
  apply le_trans _ (le_add_of_nonneg_right (width_nn R p u q hf z))
  exact single_le_sum (f := fun a => centeredWidth (restricted R p u q f)
    (q ∘ labels R p u q) (y a ∘ labels R p u q))
    (fun _ _ => width_nonneg (minor_submodular _ hf _) (minor_empty _ _ _) _ _) (mem_univ k)

theorem total_budget (hR : 0 < R) (p : Fin 2) (m : ℕ) (hf : IsSubmodular f)
    (he : f ∅ = 0) (q : ι → ℝ) (y : Y → ι → ℝ) (z : Z → ι → ℝ) :
    (∑ u : Rows m, budget R p u q f y z) ≤
      (∑ j, centeredWidth f q (y j)) + ∑ k, centeredWidth f q (z k) := by
  rw [show (fun u : Rows m => budget R p u q f y z) =
    fun u => rowWidth R p u q f y + rowWidth R p u q f z from rfl,sum_add_distrib]
  exact add_le_add (widths hR p m hf he q y) (widths hR p m hf he q z)

end Parity

variable {χ Z : Type} [Fintype χ] [DecidableEq χ] [Fintype Z]
  {n d : ℕ} {s : Budget.Scale} {E : Finset χ} {he : E.Nonempty}
  {a ε ζ r b : ℝ} {lift : ι ↪ χ} {l : χ → χ → ℝ}
  {v : Data χ n} {k : FieldIndex n (Fintype.card χ)}
  (P : Plan q (angles a ε ζ d v k lift) (count a (span ζ d) r k.1)
    (n^2) (quarter (d+k.1)) (period ζ (d+k.1)) ζ
    (activeSet E lift) (tolerance n) (precision n))
  (i : Families (count a (span ζ d) r k.1)) (j : Rows (n^2))
  {y : Region (period ζ (d+k.1) i.1) i.2 j q → ℝ}

theorem Series.residuals (H : Series s E he l r a ε ζ b d v)
    (hf : IsSubmodular f)
    (hy : IsBase (restricted (period ζ (d+k.1) i.1) i.2 j q f) y)
    (hq : lovasz (restricted (period ζ (d+k.1) i.1) i.2 j q f)
      (q ∘ labels (period ζ (d+k.1) i.1) i.2 j q) =
      ∑ x, (q ∘ labels (period ζ (d+k.1) i.1) i.2 j q) x * y x)
    (z : Z → ι → ℝ) :
    (P.law i j).mean (fun t => period ζ (d+k.1) i.1 * P.residuals i j f y t) ≤
      budget (period ζ (d+k.1) i.1) i.2 j q f (freshFields lift r a ε ζ d v) z := by
  obtain ⟨ha,hk⟩ := count_active i.1.isLt
  have heq : freshFields lift r a ε ζ d v (some k) =
      field ε ζ (d+k.1) (prefield a v k) 0 ∘ lift := by
    change entry r a ε ζ d v k ∘ lift = _
    rw [entry,ite_eq_left ha]
    exact funext fun x => (folded_start ε ζ _ (prefield a v k (lift x))).symm
  refine le_trans ?_ (one_le_budget _ _ _ _ hf _ z (some k))
  rw [heq]
  refine P.residuals_mean i j hf hy hq
    (fun t => field ε ζ (d+k.1) (prefield a v k) t ∘ lift) ?_ ?_ (tolerance_pos n).le
  · intro t _
    obtain ⟨c,hc⟩ := phase_center ε ζ (d+k.1) (prefield a v k) t
    refine ⟨c,?_⟩
    unfold angles
    rcases hc with hc | hc
    · rw [hc]; exact Or.inl rfl
    · rw [hc]; exact Or.inr rfl
  · intro t ht
    rw [(H.fold k).next (by omega)]
    rfl

end
end SFM.Sparse
