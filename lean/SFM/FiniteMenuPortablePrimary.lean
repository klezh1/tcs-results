module

public import SFM.FrozenBankCompatible
public import SFM.FiniteMenuLedgerUse

/-!
# A primary receipt that survives changes elsewhere

The future projection may differ in its dimension, block partition
and outside geometry. Only equivalent local views have to be supported.
This formulation retains the choice of the comparison phase until all
the purchases have been combined.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open BaseField BaseField.Windows FilterMesh FilterPilot InformationCost
open FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m d : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} (J : Projection W g) (J' : Projection Y g')
    {k k' : E.SlotIndex} (D : Design W.current k n d) (D' : Design Y.current k' n d)
    (M : Global n) (f : Ω → Addr n → ℝ) (ρ : Labels (Fin n) (Fin m))
    (paid : List (Addr n)) (rows : Finset Ω)

def Admits (_J' : Projection Y g') (w : Window (Index m) d) :=
  Nonempty (Region (width w.1) w.2 J.active.layout.q) →
    Current.Active.omitted (H := W.current) (width w.1) w.2 →
    Current.Active.omitted (H := Y.current) (width w.1) w.2

def PortablePrimary (w : Window (Index m) d) :=
  ∀ {R' T' : E.Row} {Z' : Finset (Index m)} {Y : E.Watch R' T' Z'} {g' : Ground m}
    (J' : Projection Y g') {k' : E.SlotIndex} (D' : Design Y.current k' n d),
    SamePrimary J J' D D' w → Admits J J' w →
    D'.PrimaryPermit J'.active M f (compose ρ g'.labels) paid rows w

namespace PortablePrimary
variable {J J' D D' M f ρ paid rows} {w : Window (Index m) d}
    (P : PortablePrimary J D M f ρ paid rows w)
include P

theorem now : D.PrimaryPermit J.active M f (compose ρ g.labels) paid rows w :=
  P J D (SamePrimary.refl J D w) (fun _ => id)

theorem move (e : SamePrimary J J' D D' w) (ha : Admits J J' w) :
    PortablePrimary J' D' M f ρ paid rows w :=
  by
    intro _ _ _ _ _ j _ d h hb
    refine P j d (e.trans h) ?_
    rintro ⟨i⟩ ho
    exact hb ⟨e.clean.localEquiv i⟩ (ha ⟨i⟩ ho)

theorem restrict {q : Finset Ω} {l : List (Addr n)} (hp : paid ⊆ l) (hr : q ⊆ rows) :
    PortablePrimary J D M f ρ l q w := by
  intro _ _ _ _ _ j _ d h ho
  obtain ⟨a,ha,use⟩ := P j d h ho
  refine ⟨a,ha.restrict (List.Subset.refl _) hp hr,?_⟩
  intro X
  exact use { X with keep := X.keep.trans hr, longer := List.Subset.trans hp X.longer }

end PortablePrimary
end
end SFM.LiveProgress.Reset.Projection
