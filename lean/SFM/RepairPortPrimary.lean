module

public import SFM.RepairPortEnergy
public import SFM.RepairPortPrice
public import SFM.FilterPrimaryBill
public import SFM.FrozenBankCompatible

/-!
# The primary pilot invoice survives a clean change of watch

The common expanded minor includes the entire fixed prefix. Greedy
prices use the unchanged source order. The final unsigned budget and
every signed trial value are therefore preserved separately.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection.SamePrimary
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open BaseField BaseField.Windows FilterMesh FilterPilot Repair.Port
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m d : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)} {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} {J : Projection W g} {J' : Projection Y g'}
    {k k' : E.SlotIndex} {D : Design W.current k n d} {D' : Design Y.current k' n d}
    {w : Window (Index m) d} (p : SamePrimary J J' D D' w)
    (ρ : Labels (Fin n) (Fin m)) (f : Finset (Fin n) → ℝ)

include p

theorem primaryBudget_eq :
    D.primaryBudget J.active w.1 w.2 (table (compose ρ g.labels) f) =
    D'.primaryBudget J'.active w.1 w.2 (table (compose ρ g'.labels) f) := by
  rw [Design.primaryBudget,Design.primaryBudget,FilterPilot.budget,FilterPilot.budget]
  refine sum_congr rfl fun t _ => ?_
  refine Relabel.width (p.clean.regionEquiv (width w.1) w.2)
    (p.clean.minor_eq (width w.1) w.2 ρ f) ?_ ?_
  · exact fun i => p.clean.q_eq i
  · exact fun i => p.clean.signed_eq D D' p.fixed i t

theorem primaryBill_eq (x : Region (width w.1) w.2 J.active.layout.q)
    (x' : Region (width w.1) w.2 J'.active.layout.q) (A : ℕ) (t : ℝ × Fin (phases d)) :
    D.primaryBill J.active w.1 x A (table (compose ρ g.labels) f) t =
    D'.primaryBill J'.active w.1 x' A (table (compose ρ g'.labels) f) t := by
  have hb := p.primaryBudget_eq ρ f
  rw [Design.primaryBudget,Design.primaryBudget] at hb
  rw [Design.primaryBill,Design.primaryBill,FilterPilot.charge,FilterPilot.charge,hb]
  refine invoice_eq (p.clean.regionEquiv (width w.1) w.2)
    (p.clean.minor_eq (width w.1) w.2 ρ f)
    (p.clean.price_eq (width w.1) w.2 ρ f x x') ?_ ?_ ?_ _ _ _ _ _ _ _
  · exact fun i => p.clean.q_eq i
  · exact fun i => p.clean.pull_eq D D' p.fixed i w.1
  · exact fun z i => p.clean.signed_eq D D' p.fixed i z

end
end SFM.LiveProgress.Reset.Projection.SamePrimary
