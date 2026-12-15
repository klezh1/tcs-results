module
public import SFM.FilterPrimaryRawCell
public import SFM.BaseFieldPrimaryLookup
public import SFM.BaseFieldPrimaryWinner
public import SFM.FiniteMenuPortablePrimary
public import SFM.BaseFieldNumeric

/-!
# Fully reusable primary receipts

Pull the new pooled phase assignment back to the original chart,
replay the original selector, then push its winning comparison to
the current chart. The retained law may change in the meantime.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open BaseField BaseField.Windows FilterMesh FilterPilot InformationCost
open FiniteMenu FiniteMenu.Catalogue InternalPrice
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m d : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row}
    {Z : Finset (Index m)} {W : E.Watch R T Z}
    {g : Ground m} (J : Projection W g)
    {k : E.SlotIndex} (D : Design W.current k n d)
    (M : Global n) (f : Ω → Addr n → ℝ) (ρ : Labels (Fin n) (Fin m))
    {paid : List (Addr n)} {rows : Finset Ω}
    {β : Type} [LinearOrder β] {r : Fin g.size ↪ β}
    {ν : SlabSlack.Law Ω} {l : List (Addr n)}
    {V : Site ν f M.target l (compose ρ g.labels) J.active.layout}
    {U : V.Measurements r (Design.scale J.active k)}
    (B : D.PrimaryPilots J.active U) (i : D.CellSet J.active U → Fin M.letters)
    (hs : Fintype.card (Fin g.size) ≤ n) (a : D.CellSet J.active U)

set_option maxHeartbeats 1600000 in
theorem portable_cell (h : Large s n) (hm : m ≤ n) (hM : M.Sized)
    (hr : rows ⊆ ν.support) (hl : l ⊆ paid)
    (hf : ∀ o ∈ rows, ¬ (B.batch (subdivision_pos s n)).bad i o)
    (fund : Design.Funded J.active f (compose ρ g.labels) paid rows
      (B.localActs (subdivision_pos s n) i hs a))
    (read : B.Receipt (subdivision_pos s n) i hs a paid) :
    PortablePrimary J D M f ρ paid rows a.val := by
  intro _ _ _ _ g' J' _ D' p _
  have hv : Fintype.card (RestrictionAudit.Index m) ≤ n+2 := by
    rw [Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    omega
  have hs' : Fintype.card (Fin g'.size) ≤ n :=
    (Fintype.card_fin _).le.trans (g'.size_le.trans hm)
  let x' := p.clean.regionEquiv (FilterMesh.width a.val.1) a.val.2 (B.x a)
  let t := (B.trial a).word (i a)
  let hA := subdivision_pos s n
  let Y := fun j => D'.primaryDesign J'.active a.val.1 x' hA (t j) hs'
  let q := fun j => (Y j).acts
  refine ⟨Install.pool q,p.transfer_pool (B.x a) x' hA t hs hs' ρ
    (List.Subset.refl paid) (Subset.refl rows) fund,?_⟩
  intro X pool hp Wk hW _
  obtain ⟨Z₀,hphase,hh⟩ := p.pull_primary (B.x a) x' hA t hs hs' ρ hp Wk hW
  have hsub := X.keep.trans hr
  obtain ⟨j,hj,⟨hc⟩,cost⟩ := B.winner hA i hs a Z₀ h hv (subdivision_listed h hM)
    hsub hl X.longer (fun o ho => hf o (X.keep ho)) read X.site.reply hh
  have hacts : (Y j).acts ⊆ pool :=
    fun _ he => hp ((Install.sublist q j).subset he)
  exact p.transfer_selected (B.x a) x' hA hs hs' ρ hphase X
    ((B.trial a).rawOffer hj) hsub (t j).2 hc hacts cost

end
end SFM.LiveProgress.Reset.Projection
