module

public import SFM.BaseFieldPresent
public import SFM.BaseFieldPrimaryGrid

/-!
# The primary portfolio at a paid node

The only measurements here are the ordinary terms and the paid front
masks, together with the common pool of selected calibrated pilots.
Both pressure modes and all clocks are constructed inside the proof.
-/

@[expose] public section
namespace SFM.Prior.Control.Receipts
open Finset InformationCost LiveProgress RestrictionAudit LiveProgress.Reset
open CenterUpdate InternalPrice BaseField BaseField.Windows FilterMesh FilterPilot
open scoped Classical
noncomputable section

variable {n T d : ℕ} {s : Budget.Scale}
    {Ω β σ V κ : Type} [Fintype Ω] [Fintype σ] [Fintype V] [Fintype κ]
    [DecidableEq V] [LinearOrder β] {J : Ground n → Type}
    {M : FiniteMenu.Global n} {x : Ω → {f : SetAt n → ℝ // IsSubmodular f}}
    (B : Type) [Fintype B] {u : Node T Ω J} {hu : u.positive}
    {g : Ground n} {E : Epoch g Ω} {ha : E.admitted (u.rows hu) s}
    {H : Current s V Ω σ κ} {k : κ} {R : Design H k n d}
    {P : H.Active (Fin E.restriction.size)} {r : Fin E.restriction.size ↪ β}
    {C : Site.Reached (supported (u.rows hu) E.keep (E.retained_pos _ s ha))
      (fun a => (x a).val) M.target u.paid E.restriction P.layout}
    {U : C.site.Measurements r (Design.scale P k)} {Y : R.Plans P}
    (D : Receipts M x u hu E R P Y)
    (h : U.frame.Positive) (O : P.OnRows U.frame)
    (hp : U.frame.PaidTerms M (fun a => (x a).val) u.paid)
    (large : Large s n) (hc : Fintype.card H.Survivor ≤ n)
    (hv : Fintype.card V ≤ n+2)
    (hpaid : R.primary_paid P E.restriction.labels u.paid)
    {l : List (Instruction (Fin E.restriction.size) P.Index)}
    (K : Install.Lookup P.layout.A (expand E.restriction.labels) l u.paid)
    (Q : Strips.Decisions U.frame Y)
    (hf : Embedding.factor P.Index (Design.Coordinates V κ n d) (Design.Distortion V d)
      ≤ s.p 1 / 32)
    (hm : ∀ o ∈ U.frame.ν.support, U.frame.B o = R.total P U.frame Y Q o)
    (he : Fintype.card (Design.Entries V κ n) ≤ overhead n ^ 16)
    (hk : ((univ.image H.q).card : ℝ) ≤ 863 * s.p 31999680)
    (hM : M.Sized)
    (hd : FiniteMenu.Listed M.numbers (Sparse.SceneScale.floor s)⁻¹)
    (outside : Outside (ha := ha) B h)
    (strong : Strong H) (crowd : Crowded H)
    (selected : ∀ w, R.kept P U.frame w →
      Nonempty (R.Selected P U.frame w (subdivision_pos s n) l K.phase))
    (cross : ∀ {W : Type} [Fintype W] [DecidableEq W] (X : U.frame.Windows W) {sep : ℝ},
      s.p (-32000065) ≤ sep →
      Crossings s (X.tables h) univ U.frame.distance sep (s.p 17))

include D O hp large hc hv hpaid hf hm he hk hM hd outside strong crowd selected cross

set_option maxHeartbeats 1200000 in
theorem primary_portfolio :
    Nonempty (Portfolio U.frame s (testsAt M x B s u hu) h
      ((overhead n:ℝ)^256) (U.frame.integral (R.base P))) := by
  apply D.dispatched (ha := ha) B h O hp large hc hv hpaid K Q hf hm he hk hM hd outside
    strong crowd selected cross
  intro W _ _ v F hw
  exact R.primary_grid P U Y Q v F.index F.offers hm F.parity hpaid hw hp hM large

end
end SFM.Prior.Control.Receipts
