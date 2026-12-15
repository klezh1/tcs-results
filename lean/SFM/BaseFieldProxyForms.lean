module

public import SFM.BaseFieldProxy

/-!
# Reading the two calibrated forms for a sparse fee estimate

The first form combines a dyadic invoice with the collection cost
and the four angular corners. The second is the total pilot reading.
Both are valid after a common translation of the submodular table.
-/

@[expose] public section
namespace SFM.BaseField.Scene.Design
open Finset Kernels FiniteMenu FiniteMenu.Catalogue InternalPrice.PilotRoute
open scoped Classical
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {n m e N : ℕ} {R : Scene α ι B Z} {P : Finset α} {l : List ι}
    (T : R.Design l) (proj : Finset α → Addr n) {G : Global n} {h : List (Addr n)}

def invoiceFee (P : Finset α) (I : Invoice α m e N) (t : Instruction α ι → ℝ)
    (d : ℝ) (f : Finset α → ℝ) :=
  I.value f + 16 * measuredBill R.atom f (stored t) T.collection +
    2 * R.h * R.gap f P l + T.L f t / d

theorem invoiceFormula (d : ℝ) (I : Invoice α m e N)
    (hm : m ≤ G.bound) (hd : 2^e ≤ G.bound) (hn : N ≤ G.bound)
    (hf : Listed G.numbers (2*R.h)) (ht : Schedule.Fits T.acts G)
    (t : Instruction α ι → ℝ)
    (ha : ∀ J ∈ T.acts, J.physical R.atom proj (t J) ⊆ h)
    (hp : R.corners P l proj ⊆ h.toFinset) (hi : I.reads proj ⊆ h) :
    Trial.Formula G h d (fun w off => T.invoiceFee P I t d (fun U => w (proj U)-off)) := by
  obtain ⟨r,hr,hr'⟩ := hf
  let X := Book.mk T.acts t
  let Y := Book.mk T.collect t
  have hX := X.cost_mem R.atom proj ht.sized ht.heights ((Schedule.slots _ _ n).trans ht.charge)
  have hY := Y.cost_mem R.atom proj ht.sized (fun J hj => ht.heights J (T.collect_subset hj))
    ((Schedule.slots _ _ n).trans (T.collect_cost.trans ht.charge))
  have pX := X.cost_paid R.atom proj ha
  have pY := Y.cost_paid R.atom proj (fun J hj => ha J (T.collect_subset hj))
  refine ⟨I.book proj (Y.costForm R.atom proj) (R.rectangleForm P l proj) r,
    X.costForm R.atom proj,
    I.book_mem proj ht.sized hm hd hn hY (R.rectangle_mem P l proj ht.sized) hr,
    G.sums_in hX, I.book_paid proj hi pY (R.rectangle_paid P l proj hp),pX,?_⟩
  intro w off
  rw [I.book_eval proj w off,Y.cost_eval R.atom proj w off,
      R.rectangle_eval P l proj w off,hr',X.cost_eval R.atom proj w off]
  change _ + 16 * measuredBill _ _ t (T.collection.map Instruction.anchor) + _ + _ = _
  rw [measuredBill_anchor]
  rfl

end
end SFM.BaseField.Scene.Design

namespace SFM.Sparse.Board.Job
open Finset BaseField FiniteMenu FiniteMenu.Catalogue
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [Fintype Y] [Fintype Z] [DecidableEq V]
    {s : Budget.Scale} {n m e N : ℕ} {u r C : ℝ} {D : ι → ι → ℝ} {q : ι → ℝ}
    {A : ι → Finset V} {pre : Finset V} {L : List ι}
    (J : Job Y Z s n r u C D q A pre L) (d : ℕ) (proj : Finset V → Addr n)
    (G : Global n)

theorem by_invoice (I : Invoice V m e N)
    (hm : m ≤ G.bound) (hd : 2^e ≤ G.bound) (hn : N ≤ G.bound)
    (hf : Listed G.numbers (2*J.S.h)) (ht : Schedule.Fits J.T.acts G)
    (he : ∀ f t, IsSubmodular f → J.T.good f t →
      J.T.M f pre t + J.T.L f t / (d:ℝ)^2 ≤ J.T.invoiceFee pre I t ((d:ℝ)^2) f ∧
      J.T.invoiceFee pre I t ((d:ℝ)^2) f ≤ Scene.factor J.W (SceneScale.depth n) * J.amount f) :
    J.ProxyReceipt d proj G (I.reads proj ++ (J.S.corners pre L proj).toList) := by
  intro paid h t ha
  refine ⟨J.T.invoiceFee pre I t ((d:ℝ)^2),?_,fun f => he f t⟩
  apply J.T.invoiceFormula proj _ I hm hd hn hf ht t
  · rw [J.atoms]
    exact ha
  · exact fun _ hx => List.mem_toFinset.mpr (h (List.mem_append_right _ (mem_toList.mpr hx)))
  · exact fun _ hx => h (List.mem_append_left _ hx)

end
end SFM.Sparse.Board.Job
