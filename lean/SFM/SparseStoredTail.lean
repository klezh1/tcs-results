module
public import SFM.SparseSceneCost
public import SFM.SparseQuality

/-!
# Conditional tails for the two lottery stages

A single successful stored shift suffices for the fresh trial bound.
The stored event itself has no dependency on the support or ticket.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField Widths SlabSlack Parity Board FiniteMenu
noncomputable section

namespace Batch
variable {ι Z : Type} [Fintype ι] [DecidableEq ι] [Fintype Z]
  {q : ι → ℝ} {m M N : ℕ} {R : ℝ} {p : Fin 2} {w : Rows M} {f : Finset ι → ℝ}
  {z : Z → ι → ℝ} {a δ u : ℝ} {g : Region R p w q → ℝ}

theorem stored_tail (B : Batch m N a δ u q z) (s : Budget.Scale) (hf : IsSubmodular f)
    (hg : IsBase (restricted R p w q f) g)
    (hq : lovasz (restricted R p w q f) (q ∘ labels R p w q) =
      ∑ i, (q ∘ labels R p w q) i * g i) (r : ℕ) :
    (trials (shifts B.phases) r).mean (Stored.missing
      (storedBill s R p w q f g z N a δ u) (rowWidth R p w q f z)) ≤ (1/2:ℝ)^r := by
  by_cases hR : R ≤ s.n ^ ((-1:ℝ)/3)
  · have he : storedBill s R p w q f g z N a δ u =
        shiftBill R p w q f g z N a δ u (r := m) := by
      funext k
      rw [storedBill,ite_eq_left hR]
    rw [he]
    exact B.shift_stored hg hq r
  · have he : storedBill s R p w q f g z N a δ u = fun _ : Fin m => (0:ℝ) := by
      funext k
      rw [storedBill,ite_eq_right hR]
    rw [he]
    exact Stored.tail (fun _ _ => le_rfl)
      (by rw [Law.mean_const]; exact width_nn R p w q hf z) r

end Batch

variable {ι χ Z : Type} [Fintype ι] [DecidableEq ι] [Fintype χ] [DecidableEq χ]
  [Fintype Z] {q : ι → ℝ} {f : Finset ι → ℝ}
  {n d : ℕ} {s : Budget.Scale} {E : Finset χ} {he : E.Nonempty}
  {a ε ζ r b : ℝ} {lift : ι ↪ χ} {l : χ → χ → ℝ}
  {v : Data χ n} {k : FieldIndex n (Fintype.card χ)}
  (P : Plan q (angles a ε ζ d v k lift) (count a (span ζ d) r k.1)
    (n^2) (quarter (d+k.1)) (period ζ (d+k.1)) ζ
    (activeSet E lift) (tolerance n) (precision n))
  (i : Families (count a (span ζ d) r k.1)) (j : Rows (n^2))
  {y : Region (period ζ (d+k.1) i.1) i.2 j q → ℝ} {z : Z → ι → ℝ}
  {m N L t w : ℕ} {A δ U : ℝ}

theorem Series.qualified (H : Series s E he l r a ε ζ b d v)
    (hf : IsSubmodular f)
    (hy : IsBase (restricted (period ζ (d+k.1) i.1) i.2 j q f) y)
    (hq : lovasz (restricted (period ζ (d+k.1) i.1) i.2 j q f)
      (q ∘ labels (period ζ (d+k.1) i.1) i.2 j q) =
      ∑ x, (q ∘ labels (period ζ (d+k.1) i.1) i.2 j q) x * y x)
    (B : Board m N A δ U q (freshFields lift r a ε ζ d v) z)
    (old : Fin w → Fin m)
    (hb : Stored.missing (storedBill s (period ζ (d+k.1) i.1) i.2 j q f y z N A δ U)
      (rowWidth (period ζ (d+k.1) i.1) i.2 j q f z) old = 0)
    (hp : 0 < P.survey.bill f i j)
    (out : PublicDraw (Fin t → P.Ticket i j × Fin m) L)
    (ho : out.abstractLaw = trials ((P.fresh i j (shifts B.fresh.phases) hf hp).publicDraw
      (P.fresh_covers i j (shifts B.fresh.phases) hf hp)) t) :
    let R := period ζ (d+k.1) i.1
    let x := freshFields lift r a ε ζ d v
    let J := budget R i.2 j q f x z
    ∃ e, Trial.Quality out (P.fresh i j (shifts B.fresh.phases) hf hp)
      (Plan.cutoff (quarter (d+k.1) i.1))
      (P.profileValue i j s x z N A δ U f y (old e)) (6*J) := by
  obtain ⟨e,he⟩ := (Stored.missing_eq _ _ _).mp hb
  exact ⟨e,H.quality P i j hf hy hq z ⟨B.stored_nn hy s (old e),he⟩ B.fresh hp out ho⟩

end
end SFM.Sparse
