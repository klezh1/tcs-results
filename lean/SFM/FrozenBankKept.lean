module

public import SFM.FrozenBankActive
public import SFM.BaseFieldPrimaryMass
public import SFM.FiniteMenuPortablePrimary
public import SFM.FiniteMenuLedgerSource

/-!
# A retained primary comparison was present at the older visit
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
    {g g' : Ground m} {J : Projection W g} {J' : Projection Y g'}
    {k k' : E.SlotIndex} {D : Design W.current k n d} {D' : Design Y.current k' n d}
    {M : Global n} {f : Ω → Addr n → ℝ} {ρ : Labels (Fin n) (Fin m)}
    {w : Window (Index m) d} (p : SamePrimary J J' D D' w)
    {β β' : Type} [LinearOrder β] [LinearOrder β'] {r : Fin g.size ↪ β} {r' : Fin g'.size ↪ β'}
    {ν μ : SlabSlack.Law Ω} {l l' : List (Addr n)}
    {V : Site ν f M.target l (compose ρ g.labels) J.active.layout}
    {V' : Site μ f M.target l' (compose ρ g'.labels) J'.active.layout}
    (U : V.Measurements r (Design.scale J.active k))
    (U' : V'.Measurements r' (Design.scale J'.active k'))

include p in
theorem SamePrimary.kept_before (ha : Admits J J' w) (hsub : μ.support ⊆ ν.support)
    (hk : D'.kept J'.active U'.frame w) : D.kept J.active U.frame w := by
  have h : D.active_cell J.active U.frame w := by
    obtain ⟨o,ho,hp⟩ := hk.1
    refine ⟨o,hsub ho,?_⟩
    rw [U'.sparse_table M o ho] at hp
    rw [U.sparse_table M o (hsub ho)]
    exact lt_of_lt_of_eq hp (p.fee_eq ρ (f o)).symm
  exact ⟨h,fun hh => hk.2 (ha (D.active_region J.active _ h) hh)⟩

variable (J D M f ρ) (paid : List (Addr n)) (rows : Finset Ω) (w)

theorem portable_omitted
    (h : Current.Active.omitted (H := W.current) (width w.1) w.2) :
    PortablePrimary J D M f ρ paid rows w := by
  intro _ _ _ _ _ J' _ D' p ha
  refine ⟨[],Design.unfunded_empty _ _,?_⟩
  intro X _ _ _ _ hk
  obtain ⟨i⟩ := D'.active_region J'.active _ hk.1
  exact False.elim (hk.2 (ha ⟨p.clean.localEquiv.symm i⟩ h))

end
end SFM.LiveProgress.Reset.Projection

