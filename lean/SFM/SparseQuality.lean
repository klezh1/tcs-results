module
public import SFM.SparseShift

/-!
# Coded trials at one sparse support

The stored shift event references the common list alone. At a large
period its cost is simply zero. Use one fresh word for all stored
shifts. The pilot may always compare across that entire list, since
the word has a good trial at any prescribed cheap shift except for
the geometric tail.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField Widths SlabSlack Parity FiniteMenu
noncomputable section

variable {ι χ Z : Type} [Fintype ι] [DecidableEq ι] [Fintype χ] [DecidableEq χ]
  [Fintype Z] {q : ι → ℝ} {f : Finset ι → ℝ}
  {n d : ℕ} {s : Budget.Scale} {E : Finset χ} {he : E.Nonempty}
  {a ε ζ r b : ℝ} {lift : ι ↪ χ} {l : χ → χ → ℝ}
  {v : Data χ n} {k : FieldIndex n (Fintype.card χ)}
  (P : Plan q (angles a ε ζ d v k lift) (count a (span ζ d) r k.1)
    (n^2) (quarter (d+k.1)) (period ζ (d+k.1)) ζ
    (activeSet E lift) (tolerance n) (precision n))
  (i : Families (count a (span ζ d) r k.1)) (j : Rows (n^2))
  {y : Region (period ζ (d+k.1) i.1) i.2 j q → ℝ}
  {m N L t : ℕ} {A δ U B : ℝ}

theorem Series.quality (H : Series s E he l r a ε ζ b d v)
    (hf : IsSubmodular f)
    (hy : IsBase (restricted (period ζ (d+k.1) i.1) i.2 j q f) y)
    (hq : lovasz (restricted (period ζ (d+k.1) i.1) i.2 j q f)
      (q ∘ labels (period ζ (d+k.1) i.1) i.2 j q) =
      ∑ x, (q ∘ labels (period ζ (d+k.1) i.1) i.2 j q) x * y x)
    (z : Z → ι → ℝ)
    (hb : 0 ≤ B ∧ B ≤ 2 * rowWidth (period ζ (d+k.1) i.1) i.2 j q f z)
    (fresh : Batch m N A δ U q (freshFields lift r a ε ζ d v))
    (hp : 0 < P.survey.bill f i j)
    (out : PublicDraw (Fin t → P.Ticket i j × Fin m) L)
    (ho : out.abstractLaw = trials ((P.fresh i j (shifts fresh.phases) hf hp).publicDraw
      (P.fresh_covers i j (shifts fresh.phases) hf hp)) t) :
    let R := period ζ (d+k.1) i.1
    let x := freshFields lift r a ε ζ d v
    let J := budget R i.2 j q f x z
    let W := shiftBill R i.2 j q f y x N A δ U (r := m)
    Trial.Quality out (P.fresh i j (shifts fresh.phases) hf hp)
      (Plan.cutoff (quarter (d+k.1) i.1)) (P.value i j f y B J W) (6*J) := by
  have h1 := width_nn (period ζ (d+k.1) i.1) i.2 j q hf (freshFields lift r a ε ζ d v)
  have h2 := width_nn (period ζ (d+k.1) i.1) i.2 j q hf z
  exact P.quality i j hf hy hp (H.residuals P i j hf hy hq z)
    ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h1) zero_le_two)⟩
    ((fresh.shift_mean hy hq).trans (le_add_of_nonneg_right h2))
    (fun u _ => fresh.shift_nn hy u) out ho

end
end SFM.Sparse
