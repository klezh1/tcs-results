module
public import SFM.BaseFieldRecord

/-!
# Empty ledgers for zero activation probability

The inactive window keeps the old order and contributes no pilot
addresses. The price and loss inequalities only use the untouched rows.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Slab SlabSlack LiveProgress PressureAssembly Interleave InternalPrice
open scoped Classical
noncomputable section

namespace Padding.Booked
variable {α ι W : Type} [DecidableEq α] {A : ι → Finset α} {E : W → List ι}
    {P : W → Finset α} {s : Budget.Scale} (H : Booked A E P s)

def prune : Booked A E P s := { H with
  newOrder := fun w => if 0 < H.p w then H.newOrder w else E w
  acts := fun w => if 0 < H.p w then H.acts w else []
  ledger := fun w => by
    by_cases hw : 0 < H.p w
    · rw [ite_eq_left hw,ite_eq_left hw]
      exact H.ledger w
    · rw [ite_eq_right hw,ite_eq_right hw]
      exact Ledger.idle
  support := fun w I hI => by
    split at hI
    · exact H.support w I hI
    · exact (List.not_mem_nil hI).elim
  usable := fun w I hI => by
    split at hI
    · exact H.usable w I hI
    · exact (List.not_mem_nil hI).elim
}

theorem acts_eq {w : W} (hw : 0 < H.p w) : H.prune.acts w = H.acts w :=
  ite_eq_left hw

theorem new_eq {w : W} (hw : 0 < H.p w) : H.prune.newOrder w = H.newOrder w :=
  ite_eq_left hw

theorem act {w : W} {I : Instruction α ι} (hi : I ∈ H.prune.acts w) :
    0 < H.p w ∧ I ∈ H.acts w := by
  change I ∈ (if 0 < H.p w then H.acts w else []) at hi
  split at hi
  · exact ⟨by assumption,hi⟩
  · exact (List.not_mem_nil hi).elim

def install [Fintype W] {n : ℕ} (F : Install.Family s n H.acts) :
    Install.Family s n H.prune.acts where
  positions := F.positions
  depth := F.depth
  keys := F.keys
  empty w h := by simp [prune,F.empty w h]
  total := F.total
  levels := F.levels
  width := F.width
  length w := by
    change (if 0 < H.p w then H.acts w else []).length ≤ _
    split
    · exact F.length w
    · exact Nat.zero_le _
  passes w I hI := F.passes w I (H.act hI).2
  ground w I hI := F.ground w I (H.act hI).2
  capped w I hI := F.capped w I (H.act hI).2

end Padding.Booked

namespace Booking
variable {α ι W σ β Ω : Type} [Fintype α] [Fintype ι] [Fintype σ]
    [DecidableEq α] [DecidableEq ι] [LinearOrder β]
    {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
    {V : Frame D r t Ω} {s : Budget.Scale}
    {B Z : W → Type} [∀ w, Fintype (B w)] [∀ w, DecidableEq (B w)]
    [∀ w, Fintype (Z w)] {R : ∀ w, Scene α ι (B w) (Z w)}
    {l : W → List ι} {T : ∀ w, (R w).Design (l w)}
    {P : W → Finset α} {X : V.Windows W}
    (S : Booking T X P s) {L : ℝ}
    [Fintype W] [DecidableEq W] {v : W → List ι} (hv : ∀ w, (T w).Allowed (v w))
    (U : Padding D.A l P D.order)

def pruned := U.execute V (S.book hv).prune

theorem prunedPayment (H : S.Funding L) : (S.pruned hv U).plan.Payment 200 := by
  intro o ho
  change ∑ w, X.prob w *
    measuredBill D.A (V.V o).f ((S.book hv).phase w) ((S.book hv).prune.acts w) ≤ _
  refine le_trans (sum_le_sum fun w _ => ?_) (H.charged o ho)
  by_cases h : 0 < X.prob w
  · rw [(S.book hv).acts_eq (w := w) h,S.measured hv]
  · rw [le_antisymm (le_of_not_gt h) (X.nn w),zero_mul,zero_mul]

theorem prunedOrders (H : S.Funding L) (o : Ω) (ho : o ∈ V.ν.support) :
    let G := (S.pruned hv U).plan.setting (S.prunedPayment hv U H)
    G.μ.mean (fun j => orderLoss (V.V o) (G.b o j)) ≤ L * V.B o := by
  let J := (S.pruned hv U).plan
  change J.μ.mean (fun j => orderLoss (V.V o) (J.prices o j)) ≤ _
  rw [J.average_loss]
  refine le_trans (sum_le_sum fun w _ => ?_) (H.ordered o ho)
  change X.prob w * J.pathLoss o (J.path o w) ≤ _
  by_cases h : 0 < X.prob w
  · apply mul_le_mul_of_nonneg_left _ (X.nn w)
    unfold J pruned
    rw [U.path_loss,(S.book hv).new_eq (w := w) h,← U.path_loss V (S.book hv) o w]
    exact S.path_bound hv U o w
  · rw [le_antisymm (le_of_not_gt h) (X.nn w),zero_mul,zero_mul]

end Booking
end
end SFM.BaseField
