module
public import SFM.SparsePartition
public import SFM.SparseAssembly
import Mathlib.Tactic.Positivity

/-!
# Width reconstruction from sparse strip bills

Only the bound on the total number of retained folds enters the
required strip precision. Inactive coordinates have no folds and
contribute no cost, but retain their place in the public list.
-/

@[expose] public section
namespace SFM.Sparse
open Finset Widths Lovasz Budget BaseField SignBase Greedy
open scoped Classical
noncomputable section

variable {ι H : Type*} {W : H → Type*} [Fintype ι] [DecidableEq ι]
  [Fintype H] [∀ i, Fintype (W i)]
  {q : ι → ℝ} {φ v : ℕ → ι → ℝ} {f : Finset ι → ℝ}
  {n : ℕ} {δ : ℝ}

theorem Survey.bounds (P : Survey n q φ δ H W) (hf : IsSubmodular f) (he : f ∅ = 0)
    (hc : ∀ k < n, Folds.Recenter (v k) (φ k))
    (hn : ∀ k < n, v (k+1) = Folds.magnitude (φ k))
    (hδ : 0 ≤ δ) (hcost : (n:ℝ) * δ ≤ 1/2) {u : ℝ}
    (hstop : centeredWidth f q (v n) ≤ u) :
    (∀ i w, 0 ≤ P.bill f i w) ∧
    (∑ i, ∑ w, P.bill f i w) ≤ centeredWidth f q (v 0) ∧
    centeredWidth f q (v 0) ≤ 2 * (u + ∑ i, ∑ w, P.bill f i w) := by
  obtain ⟨g,hg,hq⟩ := (lovasz_isGreatest_base hf he q).1
  have h := P.local_bounds hf he hg hq hδ
  have hr := P.recover he hc hn
  refine ⟨fun i w => (h i w).1, ?_, ?_⟩
  · apply le_trans (sum_le_sum fun i _ => sum_le_sum fun w _ => (h i w).2.1)
    rw [hr]
    exact sub_le_self _ (width_nonneg hf he _ _)
  have herr := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun w _ => (h i w).2.2
  simp only [sum_sub_distrib, ← mul_sum] at herr
  have hu := mul_le_mul_of_nonneg_left (P.budget hf he hg hq hc hn) hδ
  have hv := mul_le_mul_of_nonneg_right hcost (width_nonneg hf he q (v 0))
  linarith only [herr,hr,hu,hv,hstop]

def count (a T r : ℝ) (j : ℕ) := if active a T r j then j else 0

theorem count_le (a T r : ℝ) (j : ℕ) : count a T r j ≤ j := by
  rw [count]
  split <;> omega

theorem count_active {a T r : ℝ} {j k : ℕ} (hk : k < count a T r j) :
    active a T r j ∧ k < j := by
  rw [count] at hk
  split at hk
  · exact ⟨by assumption,hk⟩
  · omega

variable {χ Z : Type*} [Fintype χ] {E : Finset χ} {he : E.Nonempty}
  {l : χ → χ → ℝ} {s : Scale} {r a ε ζ b C : ℝ}
  {lift : ι ↪ χ} {w : ι → ℝ} {raw : ι → ι → ℝ} {d : ℕ}
  {y : Data χ n} {t : FieldIndex n (Fintype.card χ)}
  [Fintype Z] [DecidableEq Z] [Nonempty Z]

/-- At an active entry, use the projected angular masks from the
rounded field at its stated height. The same expression may be used
at an inactive entry, whose fold set is empty. -/
def angles (a ε ζ : ℝ) (d : ℕ) (y : Data χ n) (t : FieldIndex n (Fintype.card χ))
    (lift : ι ↪ χ) (k : ℕ) :=
  phase ε ζ (d+t.1) (prefield a y t) k ∘ lift

theorem Series.bounds (h : Series s E he l r a ε ζ b d y)
    (live : Live s lift q w raw l r)
    (P : Survey (count a (span ζ d) r t.1) q (angles a ε ζ d y t lift) δ H W)
    (hf : IsSubmodular f) (hzero : f ∅ = 0)
    (z : Z → ι → ℝ) (hc : 1 ≤ C)
    (hsep : ∀ i u, basal s w q raw i u ≤ C * univ.sup' univ_nonempty
      (fun v => |z v i - z v u|))
    (hβ : s.p (-1) ≤ beta C (Fintype.card Z)) (ha : 4*a ≤ beta C (Fintype.card Z))
    (hδ : 0 ≤ δ) (hcost : (Nat.clog 2 (n^2) : ℝ) * δ ≤ 1/2) :
    (∀ i u, 0 ≤ P.bill f i u) ∧
    (∑ i, ∑ u, P.bill f i u) ≤ centeredWidth f q (entry r a ε ζ d y t ∘ lift) ∧
    centeredWidth f q (entry r a ε ζ d y t ∘ lift) ≤
      2 * ((∑ v, centeredWidth f q (z v)) + ∑ i, ∑ u, P.bill f i u) := by
  let K := count a (span ζ d) r t.1
  let V : ℕ → ι → ℝ := fun k =>
    if active a (span ζ d) r t.1 then field ε ζ (d+t.1) (prefield a y t) k ∘ lift else 0
  have h0 : V 0 = entry r a ε ζ d y t ∘ lift := by
    unfold V entry
    split
    · exact funext fun i => folded_start ε ζ _ (prefield a y t (lift i))
    · rfl
  rw [← h0]
  have hk : (K:ℝ) * δ ≤ 1/2 := by
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((count_le a (span ζ d) r t.1).trans (Nat.le_of_lt_succ t.1.isLt))) hδ).trans hcost
  refine P.bounds hf hzero ?_ ?_ hδ hk ?_
  · intro k hk'
    obtain ⟨ht,_⟩ := count_active hk'
    rw [show V k = field ε ζ (d+t.1) (prefield a y t) k ∘ lift from ite_eq_left ht]
    obtain ⟨c,hc'⟩ := phase_center ε ζ (d+t.1) (prefield a y t) k
    refine ⟨c,?_⟩
    unfold angles
    rcases hc' with h' | h'
    · rw [h']; exact Or.inl rfl
    · rw [h']; exact Or.inr rfl
  · intro k hk'
    obtain ⟨ht,hk''⟩ := count_active hk'
    unfold V angles
    rw [ite_eq_left ht, (h.fold t).next (by omega)]
    rfl
  · change centeredWidth f q (V K) ≤ _
    unfold V K count
    split
    · exact stopped_width live h.grid.span h.grid.tick (h.fold t) hf hzero z hc hsep hβ ha
    · rw [width_zero]
      exact sum_nonneg fun _ _ => width_nonneg hf hzero _ _

end
end SFM.Sparse
