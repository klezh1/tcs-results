module

public import SFM.LiveProgressStripBill
public import SFM.FiniteMenuLedger
public import SFM.RepairPortInverse

/-!
# Physical addresses and replay certificates for sparse rows
-/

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


/-- Give the local port its ordinal type before specializing the clocks. -/
abbrev ordinalWire (J : Projection W g) (a : ℝ) (z : ℤ)
    (v : BaseField.Windows.Region a z J.active.layout.q) :
    Port (Fin (windowNames J a z).length) (Fin g.size) J.active.Index :=
  wire J a z v

namespace Clean

theorem shifted_address {a b : ℝ} {z z' : ℤ}
    (C : Clean J J' (BaseField.Windows.lo a z - a/4)
      (BaseField.Windows.hi a z + a/4))
    (ha : a = b) (hz : z = z')
    (v : BaseField.Windows.Region a z q₀)
    (v' : BaseField.Windows.Region b z' q₁)
    (he : (windowNames J a z).length = (windowNames J' b z').length)
    (U : Finset (Fin (windowNames J a z).length)) :
    expand (compose ρ g.labels) ((wire J a z v).side U) =
      expand (compose ρ g'.labels) ((wire J' b z' v').side
        (U.map (finCongr he).toEmbedding)) := by
  subst b z'
  exact C.address a z ρ v v' U

end Clean

variable (J D) (M : FiniteMenu.Global n) (f : Ω → Addr n → ℝ)
  (paid : List (Addr n)) (rows : Finset Ω)
  {b : ℕ} (A : D.Plans J.active) (S : Sparse.Subdivision s b)
  (hc : 2 * Boost.distortion (Fintype.card (Index m)) ≤ s.p 1)
  (hs : Fintype.card (Fin g.size) ≤ n)
  (j i w)
  {c : ℕ} (P : Port (Fin c) (Fin g.size) J.active.Index)

set_option maxHeartbeats 350000 in
def StripWord (a : Word c) : Prop :=
  let localActs := a.map (fun I => (P.push I).anchor)
  Design.Funded J.active f (compose ρ g.labels) paid rows localActs ∧
    ∀ (X : Design.Inspection (k := k) J.active M f (compose ρ g.labels) paid rows)
      (pool : List (Instruction (Fin g.size) J.active.Index)), localActs ⊆ pool →
      ∀ W : Install.Lookup J.active.layout.A (expand (compose ρ g.labels)) pool X.m,
        X.Accurate W → D.CellChoice J.active X.U.frame A S hc hs W.phase j i w pool

end
end SFM.LiveProgress.Reset.Projection
