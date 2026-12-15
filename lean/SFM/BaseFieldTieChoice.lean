module

public import SFM.BaseFieldChoice

/-!
# A stable comparison at a single tied position

The public rule chooses the shortest valid word using only the
orders, the common payment metric and the local price and width
functions. In particular, a position already in order is free.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots
open scoped Classical
noncomputable section

variable {α ι B Z Z' : Type} [DecidableEq α] [Fintype B] [DecidableEq B]
    [Fintype Z] [Fintype Z'] {R : Scene α ι B Z} {P : Finset α} {l : List ι}
    (W : R.Witness Z')

def SortedAt (P : Finset α) (l : List ι) (d k : ℕ) (a : List (Instruction α ι)) :=
  R.Ready a ∧ Ledger R.atom P l (R.sorted l) a ∧ a.length ≤ R.callsAt d k ∧
    ∀ f, IsSubmodular f →
      R.Drop f P l (R.sorted l) ∧
      bill R.atom f a ≤ tieCoefficient W * W.J f P l + R.costAt d * R.residual f P l

def TieWord (P : Finset α) (l : List ι) (a : List (Instruction α ι)) :=
  R.Ready a ∧ Ledger R.atom P l (R.sorted l) a ∧ ∀ f, IsSubmodular f →
    R.Drop f P l (R.sorted l) ∧ bill R.atom f a ≤ tieCoefficient W * W.J f P l

def tieAt (P : Finset α) (l : List ι) := shortest (TieWord W P l)

variable [Nonempty Z] [Nonempty Z']

theorem tieAt_ok (h : R.Segment P l) (hs : R.Stock) (hn : l ≠ [])
    (ht : R.Tied l) : TieWord W P l (tieAt W P l) ∧ (tieAt W P l).length ≤ 1 := by
  have hp := R.sorted_perm l
  obtain ⟨I,hi,hl,hc⟩ := install_individual h hs hn hp
  have hw : TieWord W P l [I] := by
    refine ⟨hi,hl,?_⟩
    intro f hf
    refine ⟨?_,?_⟩
    · rw [Drop,ht.ordered.equal (ht.perm hp).ordered hp,sub_self,abs_zero]
      exact mul_nonneg zero_le_two (sub_nonneg.mpr (h.optimal hf))
    · simp only [bill,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      rw [tieCoefficient,mul_assoc]
      exact (hc f).trans (mul_le_mul_of_nonneg_left (ht.diameter_bound W hf) (by positivity))
  exact shortest_valid hw

theorem tieAt_valid (h : R.Segment P l) (hs : R.Stock) (hn : l ≠ [])
    (ht : R.Tied l) : SortedAt W P l 0 1 (tieAt W P l) := by
  obtain ⟨⟨hr,hl,hc⟩,hn⟩ := tieAt_ok W h hs hn ht
  refine ⟨hr,hl,hn.trans ?_,?_⟩
  · simp [callsAt]
  intro f hf
  exact ⟨(hc f hf).1,le_add_of_le_of_nonneg (hc f hf).2
    (mul_nonneg (R.costAt_nn _) (h.residual_nn hf))⟩

omit [Nonempty Z] in
theorem tieAt_idle (h : R.Segment P l) (ho : R.Ordered l) (he : R.sorted l = l) :
    tieAt W P l = [] := by
  apply shortest_empty
  unfold TieWord
  rw [he]
  refine ⟨.empty,.idle,?_⟩
  intro f hf
  refine ⟨by simp [Drop],?_⟩
  simp only [bill,List.map_nil,List.sum_nil]
  exact mul_nonneg (tieCoefficient_nn W) (h.J_nn W hf ho)

end
end SFM.BaseField.Scene
