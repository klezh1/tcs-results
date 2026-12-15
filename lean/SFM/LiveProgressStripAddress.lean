module

public import SFM.LiveProgressStripWire

/-! # Correspondence of sparse addresses. -/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Sparse.Parity
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    {J : Projection W g} {J' : Projection Y g'}
    {d : ℕ} {k k' : E.SlotIndex}
    {D : Design W.current k n d} {D' : Design Y.current k' n d}
    {j : Design.Entries (Index m) E.SlotIndex n}
    {i : D.Groups j} {i' : D'.Groups j} {w : Rows (n^2)}
    (p : SameStrip J J' D D' j i i' w)
    (ρ : Labels (Fin n) (Fin m))

local notation "H₀" => Design.height D j i
local notation "H₁" => Design.height D' j i'
local notation "q₀" => J.active.layout.q
local notation "q₁" => J'.active.layout.q
local notation "x₀" => number (Prod.snd i) w
local notation "x₁" => number (Prod.snd i') w
open Repair Repair.Port BaseField FiniteMenu.Catalogue InternalPrice



namespace SameStrip

include p in
theorem address
    (v : BaseField.Windows.Region H₀ x₀ J.active.layout.q)
    (v' : BaseField.Windows.Region H₁ x₁ J'.active.layout.q)
    (U : Finset (Fin (windowNames J H₀ x₀).length)) :
    RestrictionAudit.expand (compose ρ g.labels) ((wire J H₀ x₀ v).side U) =
      RestrictionAudit.expand (compose ρ g'.labels) ((wire J' H₁ x₁ v').side
        (U.map (finCongr p.size).toEmbedding)) :=
  p.band.clean.shifted_address ρ p.height (congrArg (fun u => number u w) p.parity)
    v v' p.size U


end SameStrip
end
end SFM.LiveProgress.Reset.Projection
