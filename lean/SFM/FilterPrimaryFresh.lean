module
public import SFM.FilterPrimaryPortable
public import SFM.InternalPricePrimaryInvoice

/-!
# Purchasing the reusable primary cells of a joint pilot word

Only cells designated for refresh contribute to the comparison pool.
The pooled charge and the fixed reads may both be shared with other
panels of the same live experiment.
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
    {b : ℕ} {Y : D.Plans J.active} {S : Sparse.Subdivision s b}
    (B : D.Launches J.active U Y S) (word : D.PilotWord J.active U)
    (hs : Fintype.card (Fin g.size) ≤ n)
    (changed : D.CellSet J.active U → Prop)
    (F : B.primary.PrimaryInvoice (subdivision_pos s n) word.1 hs changed)
    {pool : List (Instruction (Fin g.size) J.active.Index)}

theorem portable_fresh (h : Large s n) (hm : m ≤ n)
    (hr : rows ⊆ ν.support) (hl : l ⊆ paid)
    (hf : ∀ o ∈ rows, ¬ B.trials.bad word o)
    (fund : Design.Funded J.active f (compose ρ g.labels) paid rows pool)
    (cover : B.primary.pool (subdivision_pos s n) word.1 hs changed ⊆ pool)
    (read : F.fixed ⊆ paid)
    (a : D.CellSet J.active U) (ha : changed a) :
    PortablePrimary J D M f ρ paid rows a.val := by
  refine portable_cell J D M f ρ B.primary word.1 hs a h hm B.sized hr hl
    (fun o ho => (B.clear (hf o ho)).1) ?_ (F.receipt a ha paid read)
  refine fund.restrict ?_ (List.Subset.refl _) (Subset.refl _)
  exact fun _ hI => cover (B.primary.local_part (subdivision_pos s n) word.1 hs changed ha hI)

end
end SFM.LiveProgress.Reset.Projection
