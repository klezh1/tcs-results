module

public import SFM.BaseFieldClock

/-!
# The primary pressure test on a measured family

Every occupied family uses a single radius and a single mode. The
coefficient witnessing the width can come from any one of the cells.
No agreement of coefficients across different cells is required.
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

variable [DecidableEq W] [Nonempty W] (D : B.Clock)
    {E I : Type} {Y : Tests E} [Fintype I] {f : I → U.Card} {h : U.Positive}

set_option maxHeartbeats 1200000 in
theorem test (hh : Large s n) (hm : Fintype.card V ≤ n+2)
    (hu : (A:ℝ) ≤ s.p 65) (hα : Fintype.card α ≤ n)
    (O : P.OnRows U) (hB : 16384 * contactFactor d * s.p 64 * distortion V ≤ A)
    (hd : Crowded H)
    (cross : s.p (-32000065) ≤ contactScale B.j →
      Crossings s (B.windows.tables h) univ U.distance (contactScale B.j) (s.p 17))
    (grid : B.windows.Grid s)
    (hc : (B.pair D).B.Listed (B.pair D).L (B.pair D).R f)
    (M : ∀ i, (f i).Entry)
    (launch : ∀ hv : ∀ o, 0 < (B.windows.tables h).volume o,
      (B.layout D hh hm hu hα hc M hv).Launched s Y) :
    B.windows.PrimaryTest s Y h (Frame.Card.settings M) (width v) (probeCost s n d) := by
  refine ⟨grid,probeCost_nn _ _ _,?_⟩
  intro hv
  let i := Classical.arbitrary W
  have ha := B.contact i
  have he := R.primary_trees P U v B.index B.offers B.seeds hA B.phase B.designs D h O B.keep
  have hr := R.primary_regime P U v B.index B.offers B.seeds hA B.phase B.designs D h B.contact
    hh hα O hB hd i (fun w => B.mode w i) cross
  have ht := R.primary_tiles P U v B.index B.offers B.seeds hA B.phase B.designs D B.contact O hB
  have ho := R.primary_opposite P U v B.index B.offers B.seeds hA B.phase B.designs D B.contact
  obtain ⟨_,_,M₀,H₀⟩ := Frame.Windows.ProbeLayout.witnesses (launch hv)
  exact BaseField.primary_trial M₀ H₀
    R.size.le (s.pzero.symm.le.trans (s.mono (by decide))) (s.mul 3 64).symm.le
    (s.pzero.symm.le.trans (s.mono (by decide))) ha.hi ha.lower ha.upper
    (contactFactor_pos d).le R.room.contactFactor_le (width_pos v).le ha.price
    D.left.anchored ht.1 ho he.1 he.2 hr

end
end SFM.LiveProgress.Reset.Design.Bundle
