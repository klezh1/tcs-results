module

public import SFM.BaseFieldPrimaryMass
public import SFM.FiniteMenuPortablePrimary
public import SFM.FiniteMenuLedgerSource

/-!
# Entirely inactive windows remain empty under restriction

A later retained row can use only an address that was present at
the earlier visit. A clean interval preserves the fee on this row,
so no new trial needs to be launched for a previously empty cell.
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

variable (w : Window (Index m) d)
  {β : Type} [LinearOrder β] {r : Fin g.size ↪ β}
  {ν : SlabSlack.Law Ω} {l : List (Addr n)}
  {V : Site ν f M.target l (compose ρ g.labels) J.active.layout}
  (U : V.Measurements r (Design.scale J.active k))

set_option maxHeartbeats 800000 in
theorem portable_absent (hrows : rows ⊆ ν.support)
    (habs : ¬D.active_cell J.active U.frame w) :
    PortablePrimary J D M f ρ paid rows w := by
  intro _ _ _ _ _ J' _ D' h _
  refine ⟨[],Design.unfunded_empty _ _,?_⟩
  intro X _ _ _ _ hk
  obtain ⟨o,ho,hp⟩ := hk.1
  have ho' := hrows (X.keep ho)
  apply False.elim
  apply habs
  refine ⟨o,ho',?_⟩
  rw [Sparse.oracle,X.table_eq o ho] at hp
  rw [Sparse.oracle]
  have ht : (U.frame.V o).f = table (compose ρ g.labels) (f o) := by
    rw [U.table o ho']
    exact funext fun a => local_some _ _ _ a
  rw [ht]
  exact lt_of_lt_of_eq hp (h.fee_eq ρ (f o)).symm

end
end SFM.LiveProgress.Reset.Projection
