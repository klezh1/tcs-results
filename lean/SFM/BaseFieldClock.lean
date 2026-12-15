module

public import SFM.BaseFieldBundle
public import SFM.BaseFieldPortfolio
public import SFM.LiveProgressPrimaryLaunch

/-!
# From disjoint selected windows to a clock pair

The clock tapes are defined on the installed runs of the two sides.
Every taped order therefore uses the same volume, the same activation
probabilities and the same list of measured pilots.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design.Bundle
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β W : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] [Fintype W]
  {R : Design H k n d} {P : H.Active α}
  [LinearOrder β] {r : α ↪ β} {U : Frame P.layout r (scale P k) Ω}
  {hA : 0 < A} {l : List (Instruction α P.Index)} {τ : Instruction α P.Index → ℝ}
  {v : Direction (Fintype.card V) d} (B : R.Bundle P U hA l τ v W)

abbrev cell (w : W) : Window V d := ⟨v,B.index w⟩
abbrev offers (w : W) := (B.row w).Z
abbrev seeds (w : W) := (B.row w).x
abbrev phase (w : W) := (B.row w).phase
abbrev field := R.field P U B.cell B.offers
abbrev windows := B.field.windows U
abbrev scene := R.scenes P U B.cell B.offers B.seeds hA B.phase
abbrev area (w : W) := block P.layout (width v) (B.index w)
abbrev designs (w : W) : (B.scene w).Design (B.area w) := (B.row w).T
abbrev Clock := Deck B.designs P.leader

include B in
theorem card (hα : Fintype.card α ≤ n) : Fintype.card W ≤ n := by
  have hs := B.parity.card (width_pos v) P.layout.q (fun w => ⟨_,(B.seeds w).property⟩)
  exact hs.trans ((Fintype.card_le_of_injective P.leader P.leader_injective).trans hα)

omit [Fintype W] in
theorem nodup (hα : Fintype.card α ≤ n) (w : W) : (B.area w).Nodup :=
  (R.primary_segment P v (B.seeds w) hA ((B.offers w).y,B.phase w) hα).nodup

omit [Fintype W] in
theorem clock [Nonempty W] (hα : Fintype.card α ≤ n) : Nonempty B.Clock := by
  refine make_deck B.designs (P.leader (B.seeds (Classical.arbitrary W)).val)
    (B.nodup hα) ?_ P.leader_injective
  intro w u h i hw hu
  exact h (B.parity.inj (unique_index (width_pos v) (B.parity.fixed w u)
    ((mem_block P.layout i).mp hw) ((mem_block P.layout i).mp hu)))

omit [Fintype W] in
theorem keys (h : Large s n) (hm : Fintype.card V ≤ n+2) (hu : (A:ℝ) ≤ s.p 65)
    (w : W) : ((B.scene w).keys.length:ℝ) ≤ s.p 67 :=
  h.reserve_price.keys (B.scene w) ((h.sparse_ties hm R.tick).trans (pool_covers n (by decide)))
    ((FilterPilot.ratio v A).trans_le hu)

variable [DecidableEq W] (D : B.Clock)

abbrev pair := D.pair B.windows

theorem layout {I : Type} {f : I → U.Card} {h : U.Positive}
    (hh : Large s n) (hm : Fintype.card V ≤ n+2) (hu : (A:ℝ) ≤ s.p 65)
    (hα : Fintype.card α ≤ n) (hc : (B.pair D).B.Listed (B.pair D).L (B.pair D).R f)
    (M : ∀ i, (f i).Entry) (hv : ∀ o, 0 < (B.windows.tables h).volume o) :
    B.windows.ProbeLayout h (Frame.Card.settings M) D.left.side D.right.side n (s.p 67) :=
  D.layout U (R.primary_align P U B.cell B.offers B.seeds hA B.phase)
    (B.nodup hα) (B.keys hh hm hu) ((s.mono (show (67:ℤ) ≤ 32000000 by decide)).trans_eq
      (s.unit.trans R.size)) hα hc M hv

end
end SFM.LiveProgress.Reset.Design.Bundle
