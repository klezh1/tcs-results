module

public import SFM.BaseFieldPrimaryChartEq
public import SFM.FrozenBankCompatible
public import SFM.RepairPortWire

/-!
# Reusing all calibrated primary pilots through clean visits

A clean chain keeps each local coordinate, hence the complete
canonical design. The prefix-expanded query addresses and every
retained calibration inequality transfer along this identity.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection.SamePrimary
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Repair Repair.Port BaseField BaseField.Windows FiniteMenu.Catalogue InternalPrice.Install
open FilterMesh FilterPilot
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m d A : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} {J : Projection W g} {J' : Projection Y g'}
    {k k' : E.SlotIndex} {D : Design W.current k n d} {D' : Design Y.current k' n d}
    {w : Window (Index m) d} (p : SamePrimary J J' D D' w)


variable (x : Region (FilterMesh.width w.1) w.2 J.active.layout.q) (x' : Region (FilterMesh.width w.1) w.2 J'.active.layout.q)
    (hA : 0 < A) (t : ℝ × Fin (phases d))
    (hs : Fintype.card (Fin g.size) ≤ n) (hs' : Fintype.card (Fin g'.size) ≤ n)

include p

set_option maxHeartbeats 1000000 in
theorem chart_eq :
    D.primaryChart J.active w.1 x hA t hs = D'.primaryChart J'.active w.1 x' hA t hs' :=
  D.primaryChart_eq J.active w.1 x hA t D' J'.active x' hs hs' p.hOrd p.hq p.hz

set_option maxHeartbeats 1400000 in
theorem transfer_primary (ρ : Labels (Fin n) (Fin m))
    {f : Ω → Addr n → ℝ} {paid paid' : List (Addr n)} {S S' : Finset Ω}
    {oldpool : List (Instruction (Fin g.size) J.active.Index)}
    (hL : (D.primaryDesign J.active w.1 x hA t hs).acts ⊆ oldpool)
    (hh : paid ⊆ paid') (hw : S' ⊆ S)
    (hok : Funded J.active.layout.A (RestrictionAudit.expand (compose ρ g.labels)) oldpool paid S
      (fun o => table (compose ρ g.labels) (f o))) :
    Funded J'.active.layout.A (RestrictionAudit.expand (compose ρ g'.labels))
      (D'.primaryDesign J'.active w.1 x' hA t hs').acts paid' S'
      (fun o => table (compose ρ g'.labels) (f o)) := by
  have he := p.chart_eq x x' hA t hs hs'
  have ha := castWord_congr Chart.size (fun U => U.choose.acts) he (p.clean.window_size (FilterMesh.width w.1) w.2)
  rw [D.primary_acts] at hL
  rw [D'.primary_acts]
  exact p.clean.transferred (FilterMesh.width w.1) w.2 ρ x x' _ _ ha hL hh hw hok

end
end SFM.LiveProgress.Reset.Projection.SamePrimary
