module

public import SFM.FiniteMenuSceneReads

/-!
# No mandatory queries on an empty window

A sparse parity may have many unoccupied rows. Its quotient is zero,
so the affine rectangle term on such a row is the constant zero. The
sort invoice then has no terms and no corner address need be paid.
-/

@[expose] public section
namespace SFM.BaseField.Scene.Design
open Finset Kernels FiniteMenu FiniteMenu.Catalogue InternalPrice.PilotRoute
open scoped Classical
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {n : ℕ} {R : Scene α ι B Z} (P : Finset α) {l : List ι}
    (T : R.Design l) (proj : Finset α → Addr n) {G : Global n}
    {d N : ℕ} {o : ℝ} {pool : List (Instruction α ι)}

theorem read_count (ho : R.Ordered l)
    (hv : Runs.Small d N (fun i => R.q (R.label i) - o) l)
    (hm : R.positions l * (R.keys.length+1) ≤ G.bound)
    (hd : 2^d ≤ G.bound) (hn : N ≤ G.bound)
    (hf : Listed G.numbers (2*R.h))
    (u : Schedule.Fits pool G) (hs : T.acts.Sublist pool) :
    ∃ reads : List (Addr n),
      reads.length ≤ (if R.positions l = 0 then 0 else 2*(R.positions l * (R.keys.length+1)) + 4) ∧
      ∀ (h : List (Addr n)), reads ⊆ h →
        ∀ t : Instruction α ι → ℝ, (∀ J ∈ pool, J.physical R.atom proj (t J) ⊆ h) →
          Nonempty (T.Measured P proj G h t) := by
  by_cases hz : R.positions l = 0
  swap
  · rw [ite_eq_right hz]
    exact T.read P proj ho hv hm hd hn hf u hs
  obtain ⟨I,he⟩ := invoice P ho hv
  refine ⟨I.reads proj,by simp [Invoice.read_count,hz],?_⟩
  intro h hi t hp
  have ht : Schedule.cost T.acts n ≤ G.bound :=
    le_trans ((hs.map _).sum_le_sum (fun _ _ => Nat.zero_le _)) u.charge
  have hc := fun J hJ => u.heights J (hs.subset hJ)
  have ha := fun J hJ => hp J (hs.subset hJ)
  let B' := Book.mk T.acts t
  let C := Book.mk T.collect t
  have hB := B'.cost_mem R.atom proj u.sized hc ((Schedule.slots _ _ n).trans ht)
  have hC := C.cost_mem R.atom proj u.sized (fun J hj => hc J (T.collect_subset hj))
    ((Schedule.slots _ _ n).trans (T.collect_cost.trans ht))
  have pB := B'.cost_paid R.atom proj ha
  have pC := C.cost_paid R.atom proj (fun J hj => ha J (T.collect_subset hj))
  obtain ⟨r,hr,hr'⟩ := hf
  refine ⟨⟨I.book proj (C.costForm R.atom proj) (const 0) r,B'.costForm R.atom proj,
    I.book_mem proj u.sized hm hd hn hC (G.measured_sums G.zero_in) hr,hB,
    I.book_paid proj hi pC (const_supported 0),pB,?_,B'.cost_eval R.atom proj⟩⟩
  intro w off
  have gap_zero (f) : R.gap f P l = 0 := by
    simp [positions_nil hz,gap,Folds.gap,localTable,PriceTransport.quotient,
      PriceTransport.expand,Interleave.cover]
  rw [I.book_eval proj w off,he,C.cost_eval R.atom proj w off,eval_const,hr',M,gap_zero]
  simp only [Rat.cast_zero]
  change _ + 16 * measuredBill _ _ t (T.collection.map Instruction.anchor) + _ = _
  rw [measuredBill_anchor]

end
end SFM.BaseField.Scene.Design
