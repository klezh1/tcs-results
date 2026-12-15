module

public import SFM.LiveProgressStripRows
public import SFM.LiveProgressStripBlank
public import SFM.FiniteMenuPortableStrip

/-! # Reusable receipts for entirely uncharged sparse rows. -/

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
theorem blank (U : site.Measurements r (Design.scale J.active k)) (hsub : rows ⊆ ν.support)
    (j : Design.Entries (Index m) E.SlotIndex n) (i : D.Groups j) (w : Rows (n^2))
    (hz : ∀ o ∈ rows, D.bills J.active U.frame (strips J D) j i w o = 0) :
    PortableStrip J D M f ρ paid rows h hm hv j i w := by
  intro _ _ _ _ _ J' _ D' i' p _
  refine ⟨[],Design.unfunded_empty _ _,fun X pool _ F _ => ?_⟩
  apply Design.CellChoice.blank
  intro o ho
  have he := p.bill_eq ρ (f o) (A := strips J D) (B := strips J' D')
    (p.canonical (survey J D) (survey J' D'))
  have hh := hz o (X.keep ho)
  have hf : (U.frame.V o).f = table (compose ρ g.labels) (f o) := by
    rw [U.table o (hsub (X.keep ho))]
    funext a
    exact local_some _ _ _ a
  unfold Design.bills Sparse.oracle at hh ⊢
  rw [X.table_eq o ho]
  rw [hf] at hh
  exact he.symm.trans hh

end PortableStrip
end
end SFM.LiveProgress.Reset.Projection
