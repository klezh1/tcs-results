module

public import SFM.CenterUpdateEarlier

/-!
# Installed fields when the reset is unchanged

Two visits with a common watch have identical marks, installed positions,
primary ramps and auxiliary entries. Only the current low-support slots
may require separate tests.
-/

@[expose] public section
namespace SFM.Prior.Control.MemoryAt.View
open Finset RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection mesh)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {g : Ground n} {X : ι → SetAt n} {b : ℕ}
    {A W A' : MemoryAt s G ι g} (P : View X b A W) (Q : View X b A' W)
    (he : A.base.μ = A'.base.μ) (h : Large s n)

include P Q in
theorem same_birth : A.base.μ = A'.base.μ := P.same.symm.trans Q.same

theorem same_marks :
    (A.next X b P.ready).old = (A'.next X b Q.ready).old :=
  (A.stays X b W P.ready P.old P.quiet).trans (A'.stays X b W Q.ready Q.old Q.quiet).symm

theorem same_position : (P.earlier Q he).position = Q.screen.position :=
  (P.earlier Q he).same_position Q.screen (P.same_marks Q)

theorem same_bank : ∀ j z i,
    ((P.resident Q he h).bank j).raw z i = ((Q.design h).bank j).raw z i :=
  (P.earlier Q he).bank_eq (Q.palette h) P.count (P.prior_identity Q he)
    Q.screen Q.count Q.identity (P.same_marks Q)

theorem same_auxiliary : (P.resident Q he h).aux = (Q.design h).aux :=
  (P.earlier Q he).same_auxiliary Q.screen (P.same_marks Q)

theorem same_high (k : Position G g) (hk : s.p (-960000) < G.radius k.1) :
    (P.earlier Q he).current.G.outside k = Q.screen.current.G.outside k :=
  let R := A'.asRow X b W Q.ready Q.old Q.same
  let T := A'.asRow X b A Q.ready P.ready he
  (R.agrees T (P.earlier Q he).same k hk).symm.trans
    (R.agrees (A'.row X b Q.ready) Q.screen.same k hk)

end
end SFM.Prior.Control.MemoryAt.View
