module

public import SFM.BaseFieldScene

/-!
# Lovász support and local widths on an atom scan

A scan sorted on the active atoms attains the Lovász support on its
quotient, even when the quotient includes unused labels. The costs of
the two children of a sorted segment add to at most its own cost.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Interleave PriceTransport PriceTransport.Pass Slots Widths
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    (A : ι → Finset α) (s : ι → B) (f : Finset α → ℝ) (P : Finset α)
    {l m : List ι} {v : B → ℝ}

theorem scan_tight
    (hs : l.Pairwise (fun i j => v (s j) ≤ v (s i))) (t : ℝ) :
    scanResidual A s f P l (upperSet v t) = 0 := by
  rw [scanResidual,Widths.residual,scan_sum,priceScan,quotient,expand]
  induction l generalizing P with
  | nil => simp [scan,cover]
  | cons i l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hs
    by_cases hi : s i ∈ upperSet v t
    · have hu := ih (P ∪ A i) h₂
      rw [List.filter_cons_of_pos (by simpa using hi),cover,← union_assoc,scan,price,
        Function.comp_apply,ite_eq_left hi]
      linarith only [hu]
    · have hx : ∀ j ∈ i :: l, s j ∉ upperSet v t := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact hi
        exact fun h => hi ((mem_upperSet _ _ _).mpr (((mem_upperSet _ _ _).mp h).trans (h₁ j hj)))
      rw [List.filter_eq_nil_iff.mpr (fun j hj => by simp [hx j hj]),
        scan_eq_zero A _ (fun Q j hj => by simp only [price,Function.comp_apply,ite_eq_right (hx j hj),mul_zero])]
      simp [cover]

theorem scan_support (hs : l.Pairwise (fun i j => v (s j) ≤ v (s i))) :
    lovasz (quotient A P l s f) v = ∑ i, v i * coordinate A P s f l i := by
  rw [← sub_eq_zero,← lovasz_residual,lovasz]
  have hu : scanResidual A s f P l univ = 0 := by
    rw [scanResidual,Widths.residual,scan_sum,quotient,expand_univ,priceScan]
    exact sub_eq_zero.mpr (scan_price_one A f P (fun _ _ => by simp)).symm
  rw [show Widths.residual _ _ univ = 0 from hu,mul_zero,zero_add]
  exact sum_eq_zero fun t _ => mul_eq_zero_of_right _ (scan_tight A s f P hs t)

omit [Fintype B] in
theorem scan_perm (h : l.Perm m) :
    quotient A P l s f = quotient A P m s f := by
  ext S
  rw [quotient,quotient,expand,expand,Path.cover_perm A (h.filter _)]

namespace Scene

variable {R : Scene α ι B Z} {P : Finset α} {f : Finset α → ℝ}

def Ordered (R : Scene α ι B Z) (l : List ι) :=
  l.Pairwise fun i j => R.q (R.label j) ≤ R.q (R.label i)

def localTable (R : Scene α ι B Z) (f : Finset α → ℝ) (P : Finset α) (l : List ι) :=
  quotient R.atom P l R.label f

/-- The list paying for within-tie comparisons may be larger than the
list whose grid masks were calibrated. -/
structure Witness (R : Scene α ι B Z) (Z' : Type) where
  z : Z' → B → ℝ
  C : ℝ
  one : 1 ≤ C
  separates : ∀ i j, ∃ w, R.D i j ≤ C * |z w i - z w j|

def mainWitness (R : Scene α ι B Z) : R.Witness Z :=
  ⟨R.z,R.C,R.one,R.separates⟩

variable {Z' : Type} [Fintype Z']

def Witness.J (W : R.Witness Z') (f : Finset α → ℝ) (P : Finset α) (l : List ι) :=
  ∑ w, centeredWidth (R.localTable f P l) R.q (W.z w)

theorem Ordered.split (h : R.Ordered (l ++ m)) :
    R.Ordered l ∧ R.Ordered m ∧ ∀ i ∈ l, ∀ j ∈ m, R.q (R.label j) ≤ R.q (R.label i) :=
  List.pairwise_append.mp h

theorem Segment.sum_width (h : R.Segment P (l ++ m)) (hf : IsSubmodular f) (v : B → ℝ) :
    lovasz (scanResidual R.atom R.label f P l) v +
      lovasz (scanResidual R.atom R.label f (P ∪ cover R.atom l) m) v ≤
      lovasz (scanResidual R.atom R.label f P (l ++ m)) v := by
  have e (Q : Finset α) (k : List ι)
      (hk : R.Segment Q k) : scanResidual R.atom R.label f Q k univ = 0 :=
    residual_univ (scan_base R.atom R.label hf Q hk.pairs)
  rw [lovasz,lovasz,lovasz,e _ _ h,e _ _ h.split.1,e _ _ h.split.2.1]
  simp only [mul_zero,zero_add,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (residual_append R.atom R.label hf P h.split.2.2 _) (levelGap_nonneg _ _)

theorem Segment.J_append (W : R.Witness Z') (h : R.Segment P (l ++ m)) (hf : IsSubmodular f)
    (ho : R.Ordered (l ++ m)) :
    W.J f P l + W.J f (P ∪ cover R.atom l) m ≤ W.J f P (l ++ m) := by
  unfold Witness.J localTable
  rw [← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [width_eq_residual (scan_support _ _ f _ ho.split.1),
    width_eq_residual (scan_support _ _ f _ ho.split.2.1),
    width_eq_residual (scan_support _ _ f _ ho),add_add_add_comm]
  exact add_le_add (h.sum_width hf _) (h.sum_width hf _)

theorem Segment.J_nn (W : R.Witness Z') (h : R.Segment P l) (hf : IsSubmodular f) (ho : R.Ordered l) :
    0 ≤ W.J f P l := by
  unfold Witness.J localTable
  refine sum_nonneg fun w _ => ?_
  rw [width_eq_residual (scan_support _ _ f _ ho)]
  have hb := scan_base R.atom R.label hf P h.pairs
  exact add_nonneg (lovasz_nonneg (residual_nonneg hb) (residual_univ hb) _)
    (lovasz_nonneg (residual_nonneg hb) (residual_univ hb) _)

end Scene
end
end SFM.BaseField
