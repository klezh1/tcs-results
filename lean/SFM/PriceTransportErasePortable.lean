module
public import SFM.PriceTransportEraseBlank
public import SFM.LiveProgressPortableBlank

/-! # A portable empty sparse permit independent of retained support -/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Sparse.Parity FiniteMenu
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m}
    {J : Projection W g}
    {k : E.SlotIndex}
    {D : Design W.current k n (mesh s)} {ρ : Labels (Fin n) (Fin m)}
    {M : FiniteMenu.Global n} {f : Ω → FiniteMenu.Catalogue.Addr n → ℝ}
    {l paid : List (FiniteMenu.Catalogue.Addr n)} {rows : Finset Ω}
    {ν : SlabSlack.Law Ω}
    {site : Site ν f M.target l (compose ρ g.labels) J.active.layout}
    {r : Fin g.size ↪ ℕ} {U : site.Measurements r (Design.scale J.active k)}
    (h : InformationCost.Large s n) (hm : m ≤ n) (hv : Fintype.card (Index m) ≤ n+2)

namespace PortableStrip


set_option maxHeartbeats 600000 in
theorem inactive (j : Design.Entries (Index m) E.SlotIndex n) (i : D.Groups j)
    (w : Rows (n^2)) (hem : ¬ (localSet (Sparse.activeSet (W.current.G.outside j.1)
      (lift J.active)) J.active.layout.q (D.height j i) i.2 w).Nonempty) :
    PortableStrip J D M f ρ paid rows h hm hv j i w := by
  intro _ _ _ _ _ J' _ D' i' p _
  refine ⟨[],Design.unfunded_empty _ _,fun X pool _ F _ => ?_⟩
  apply Design.CellChoice.blank
  intro o ho
  have he := p.bill_eq ρ (f o) (A := strips J D) (B := strips J' D')
    (p.canonical (survey J D) (survey J' D'))
  unfold Design.bills Sparse.oracle
  rw [X.table_eq o ho]
  exact he.symm.trans ((strips J D j).blank _ i (fun hh => hem (mem_filter.mp hh).2))

theorem unoccupied (j : Design.Entries (Index m) E.SlotIndex n) (i : D.Groups j)
    (w : Rows (n^2)) (hw : w ∉ occupied (Sparse.activeSet (W.current.G.outside j.1)
      (lift J.active)) J.active.layout.q (D.height j i) (n^2) i.2) :
    PortableStrip J D M f ρ paid rows h hm hv j i w :=
  inactive h hm hv j i w fun hem => hw (mem_filter.mpr ⟨mem_univ _,hem⟩)

end PortableStrip
end
end SFM.LiveProgress.Reset.Projection
