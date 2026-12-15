module

public import SFM.RestrictionAuditStrip
public import SFM.FiniteMenuSlot
public import SFM.LiveProgressGridSize
public import SFM.FiniteMenuLedgerUse

/-!
# Reusable sparse comparison receipts

When the marked support or the representative alphabet changes, a
row can still use its old tests on any equivalent physical band.
The local depth and row parity are part of this comparison.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open BaseField BaseField.Windows FilterMesh FilterPilot InformationCost
open FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} (J : Projection W g) (J' : Projection Y g')
    {k k' : E.SlotIndex} (D : Design W.current k n (mesh s)) (D' : Design Y.current k' n (mesh s))
    (M : Global n) (f : Ω → Addr n → ℝ) (ρ : Labels (Fin n) (Fin m))
    (paid : List (Addr n)) (rows : Finset Ω)

variable (h : Large s n) (hm : m ≤ n) (hv : Fintype.card (Index m) ≤ n+2)
    (j : Design.Entries (Index m) E.SlotIndex n)
    (i : D.Groups j) (i' : D'.Groups j) (w : Sparse.Parity.Rows (n^2))

def PortableStrip :=
  ∀ {R' T' : E.Row} {Z' : Finset (Index m)} {Y : E.Watch R' T' Z'} {g' : Ground m}
    (J' : Projection Y g') {k' : E.SlotIndex} (D' : Design Y.current k' n (mesh s))
    (i' : D'.Groups j) (p : SameStrip J J' D D' j i i' w), p.Guard h →
    D'.StripPermit J'.active M f (compose ρ g'.labels) paid rows
      (strips J' D') h.split_rate.choose_spec.1 (h.boost hv)
      ((Fintype.card_fin _).le.trans (g'.size_le.trans hm)) j i' w

namespace PortableStrip
variable {J J' D D' M f ρ paid rows h hm hv j i i' w}
    (P : PortableStrip J D M f ρ paid rows h hm hv j i w)
include P

theorem now :
    D.StripPermit J.active M f (compose ρ g.labels) paid rows
      (strips J D) h.split_rate.choose_spec.1 (h.boost hv)
      ((Fintype.card_fin _).le.trans (g.size_le.trans hm)) j i w :=
  P J D i (SameStrip.refl J D j i w) (SameStrip.guard_refl h J D j i w)

theorem move (e : SameStrip J J' D D' j i i' w) (guard : e.Guard h) :
    PortableStrip J' D' M f ρ paid rows h hm hv j i' w := by
  intro _ _ _ _ _ u _ b t p hg
  exact P u b t (e.trans p) (SameStrip.guard_trans guard hg)

theorem restrict {q : Finset Ω} {l : List (Addr n)} (hp : paid ⊆ l) (hr : q ⊆ rows) :
    PortableStrip J D M f ρ l q h hm hv j i w := by
  intro _ _ _ _ _ u _ b t p hg
  obtain ⟨a,ha,use⟩ := P u b t p hg
  refine ⟨a,ha.restrict (List.Subset.refl _) hp hr,?_⟩
  intro X
  exact use { X with keep := X.keep.trans hr, longer := List.Subset.trans hp X.longer }

end PortableStrip
end
end SFM.LiveProgress.Reset.Projection
