module
public import SFM.FilterPrimaryFresh
public import SFM.BaseFieldPrimaryAbsent
public import SFM.FrozenBankKept

/-!
# The whole primary panel from one packet and its retained receipts

The joint invoice pays the designated cells. Earlier receipts suffice
for the others. No trial is required in a cell with zero physical fee
or in a narrow cell inside a surviving slab.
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

theorem portable_missing (U : V.Measurements r (Design.scale J.active k))
    (w : Window (RestrictionAudit.Index m) d)
    (hr : rows ⊆ ν.support) (hk : ¬ D.kept J.active U.frame w) :
    PortablePrimary J D M f ρ paid rows w := by
  by_cases hp : D.active_cell J.active U.frame w
  · exact portable_omitted J D M f ρ (paid := paid) (rows := rows) (w := w) (by_contra fun hn => hk ⟨hp,hn⟩)
  exact portable_absent J D M f ρ paid rows w U hr hp

variable {b : ℕ} {Y : D.Plans J.active} {S : Sparse.Subdivision s b}
    (B : D.Launches J.active U Y S) (word : D.PilotWord J.active U)
    (hs : Fintype.card (Fin g.size) ≤ n)
    (changed : D.CellSet J.active U → Prop)
    (F : B.primary.PrimaryInvoice (subdivision_pos s n) word.1 hs changed)
    {pool : List (Instruction (Fin g.size) J.active.Index)}

theorem portable_panel (h : Large s n) (hm : m ≤ n)
    (hr : rows ⊆ ν.support) (hl : l ⊆ paid)
    (hf : ∀ o ∈ rows, ¬ B.trials.bad word o)
    (fund : Design.Funded J.active f (compose ρ g.labels) paid rows pool)
    (cover : B.primary.pool (subdivision_pos s n) word.1 hs changed ⊆ pool)
    (read : F.fixed ⊆ paid)
    (old : ∀ a, ¬ changed a → PortablePrimary J D M f ρ paid rows a.val)
    (w : Window (RestrictionAudit.Index m) d) :
    PortablePrimary J D M f ρ paid rows w := by
  by_cases hk : D.kept J.active U.frame w
  · let a : D.CellSet J.active U := ⟨w,hk⟩
    by_cases ha : changed a
    · exact portable_fresh J D M f ρ B word hs changed F h hm hr hl hf fund cover read a ha
    exact old a ha
  exact portable_missing J D M f ρ U w hr hk

end
end SFM.LiveProgress.Reset.Projection
