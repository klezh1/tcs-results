module

public import SFM.FiniteMenuPilotWord
public import SFM.FilterPrimarySizes
public import SFM.SparseFreshBatch
public import SFM.BaseFieldSubdivision
public import SFM.RelativeGainSparse

/-!
# One word for the comparison experiments at a measured front

The primary and stored draws use the front observations alone.
Each fresh success test is interpreted with its own stored shift.
The word bound leaves room for another n calibration instructions.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows FilterMesh FilterPilot
open Widths FiniteMenu FiniteMenu.Catalogue InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Addr n → ℝ}
  {l : List (Addr n)} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  (U : D.Measurements r (scale P k)) (Y : R.Plans P) (S : Sparse.Subdivision s b)

abbrev PilotWord := Batch.Word M (R.CellSet P U) R.Cell R.Cell

def wordSize := Fintype.card (R.CellSet P U) + (Fintype.card R.Cell + Fintype.card R.Cell)

theorem word_count (h : Large s n) (he : Fintype.card (Entries V κ n) ≤ overhead n ^ 16) :
    R.wordSize P U + n ≤ n^50 := by
  have hn : 2 ≤ n := h.two
  have hc : Fintype.card R.Cell ≤ n^48 :=
    (R.cell_count h he).trans (Nat.pow_le_pow_right (by omega) (by decide))
  exact Parameters.pilot_room hn (R.pilot_count P U) hc hc (Nat.le_self_pow (by decide) _)

structure Launches where
  sized : M.Sized
  primary : R.PrimaryPilots P U
  strips : R.Elections P Y S M (Masks.project ρ P.layout.A) l
  valid : R.Eligible P U.frame Y S M (Masks.project ρ P.layout.A) l strips

set_option maxHeartbeats 600000 in
theorem launches (h : Large s n) (hM : M.Ready) (hp : R.primary_paid P ρ l)
    (hs : R.PaidStrips P Y (Masks.project ρ P.layout.A) l) :
    Nonempty (R.Launches P U Y S) := by
  obtain ⟨B⟩ := R.primary_pilots P U h hM hp
  obtain ⟨E, hv⟩ := R.elect P U.frame Y S M _ l hM.sized hs D.reply
    (fun o ho => ⟨_,U.sparse_table M o ho⟩)
  exact ⟨⟨hM.sized,B,E,hv⟩⟩

namespace Launches
variable {R P U Y S} (B : R.Launches P U Y S)

def trials : Packet M ν (R.PilotWord P U) (R.wordSize P U) :=
  (B.primary.batch (subdivision_pos s n)).pilots (R.oldBatch P U.frame S B.sized)
    (R.freshBatch P U.frame Y S B.sized B.strips B.valid)

theorem clear {w : R.PilotWord P U} {o : Ω} (hw : ¬B.trials.bad w o) :
    ¬ (B.primary.batch (subdivision_pos s n)).bad w.1 o ∧
    ¬ (R.oldBatch P U.frame S B.sized).bad w.2.1 o ∧
    ¬ (R.freshBatch P U.frame Y S B.sized B.strips B.valid w.2.1).bad w.2.2 o :=
  Batch.pilots_safe _ _ _ hw

end Launches
end
end SFM.LiveProgress.Reset.Design
