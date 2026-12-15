module

public import SFM.RestrictionAuditSetupCase
public import SFM.FiniteMenuProjectedLaw

/-!
# Returning the winning ticket and its measured charge

The adapter is valid on every terminal path at the original call
and bit budgets. A later policy can read the exact emitted charge
without rerunning the installation, even if its value was used to
select the ticket.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup
open Finset Kernels MeasuredSample PriceTransport FiniteMenu FiniteMenu.Simulation
open scoped Classical
noncomputable section

structure Offer (α Y : Type) where
  ready : History α → Y → Prop
  charge : Y → Table α → ℝ
  result : Goal α Y

namespace Offer

variable {α Y : Type} [Fintype α] [DecidableEq α] (A : Offer α Y)
    {h : History α} {q b : ℕ}

def decoder := pair (Ticket A.ready) (scalar α)

def joint : Goal α (Y × ℝ) :=
  fun f g => A.result f fun y => g (y,A.charge y f)

theorem timed (ht : Timed h q b (Ticket A.ready) A.result)
    (hc : ∀ l y, A.ready l y → Measured l (A.charge y)) :
    Timed h q b A.decoder A.joint := by
  refine Ticket.post ht (d := 0) (e := 0)
    (k := fun y f g => g (y,A.charge y f)) ?_
  intro l _ y hy
  obtain ⟨a,ha,hv⟩ := hc l y (Ticket.get hy)
  refine (Timed.result (D := A.decoder) (ha.map fun c => (y,c))
    (fun _ hl f => ⟨Ticket.extend hy hl,support_mono (hv f).1 (fun _ hq => hl hq)⟩)).congr ?_
  exact fun f _ g => congrArg g (Prod.ext rfl (hv f).2)

structure Script (h : History α) (q b : ℕ) where
  F : MeasuredSample.Forms α
  strategy : Strategy F A.decoder h q b
  safe : ∀ r, Safe A.decoder.paid (strategy r)
  payoff : ∀ f, IsSubmodular f → ∀ g : Y × ℝ → ℝ,
    Simulation.payoff (menu F) f (fun c => g (A.decoder.eval f c))
      (strategy (observe F f h)) = A.joint f g

theorem script (ht : Timed h q b A.decoder A.joint) :
    Nonempty (A.Script h q b) := by
  obtain ⟨F,hF⟩ := ht
  obtain ⟨p,hs,hp⟩ := hF F (Subset.refl _) h (List.Subset.refl _)
  exact ⟨⟨F,p,hs,hp⟩⟩

end Offer
end
end SFM.RestrictionAudit.Setup
