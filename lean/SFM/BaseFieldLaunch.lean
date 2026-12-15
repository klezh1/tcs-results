module

public import SFM.BaseFieldTrialAt
public import SFM.BaseFieldReceipt

/-!
# Launch and settlement of primary tests

At the controller node the paid four-mask readings supply both
orientations of the launch. The lookup and selected trial supply the
tested orders for every insertion on the same clocks.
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
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    {v : Direction (Fintype.card V) d}
    (F : R.Bundle P U.frame (subdivision_pos s n) l K.phase v W) (G : F.Clock)

include D O large hv

set_option maxHeartbeats 1500000 in
include hpaid in
theorem activate_primary (crowd : Crowded H)
    (cross : s.p (-32000065) ≤ contactScale F.j →
      Crossings s (F.windows.tables h) univ U.frame.distance (contactScale F.j) (s.p 17))
    (grid : F.windows.Grid s)
    {I : Type} [Fintype I] {f : I → U.frame.Card} (M₀ : ∀ i, (f i).Entry)
    (hl : (F.pair G).B.Listed (F.pair G).L (F.pair G).R f) :
    F.windows.PrimaryTest s (testsAt M x B s u hu) h (Frame.Card.settings M₀)
      (width v) (probeCost s n d) := by
  have hα : Fintype.card (Fin E.restriction.size) ≤ n :=
    (Fintype.card_fin _).trans_le E.restriction.size_le
  have hw := F.card hα
  have h₁ := Nat.le_self_pow (by decide : 2 ≠ 0) n
  have h₂ := Nat.le_self_pow (by decide : 44 ≠ 0) n
  have hd' := (Nat.le_succ _).trans D.windows
  have he := R.primary_align P U.frame F.cell F.offers F.seeds (subdivision_pos s n) F.phase
  apply F.test G large hv (subdivision_le large) hα O (subdivision_ge large hv R.tick)
    crowd cross grid hl M₀
  intro hz
  exact offer_primary M x B u hu E ha C U F.field
    (F.layout G large hv (subdivision_le large) hα hl M₀ hz)
    R.size D.time D.registered D.stable D.complete (hw.trans (h₁.trans hd')) (hw.trans h₂)
    (fun w => (R.field_exponent P U.frame F.cell F.offers w).trans hd')
    (G.left_set he) (G.right_set he) (R.field_paid P U.frame F.cell F.offers hpaid)

set_option maxHeartbeats 2000000 in
include hp hc hf hm he hk hM hd outside in
theorem quote_primary :
    Presented (F.pair G) s (testsAt M x B s u hu) h ((overhead n:ℝ)^256) := by
  have hα : Fintype.card (Fin E.restriction.size) ≤ n :=
    (Fintype.card_fin _).trans_le E.restriction.size_le
  obtain ⟨Q₀⟩ := Design.primary_padding P v F.index F.parity
  have hb := fun w => (F.row w).built
  have ha' := fun w => (F.row w).acts
  have hz := R.primary_recorded P U.frame v F.index F.offers F.seeds (subdivision_pos s n)
    F.phase F.designs hb F.parity large hv hα hk (subdivision_le large) hM hd K ha'
  have pay := R.primary_funded P U.frame Y Q O hf hm he v F.index F.offers F.seeds
    (subdivision_pos s n) F.phase F.designs hb K.phase (fun w => K.supports _ (ha' w))
    large hα (subdivision_le large) F.parity (fun w => (F.row w).price)
  exact D.present (ha := ha) B h O hp large hc outside _ Q₀ pay hz hM
    (R.primary_listed P U.frame F.cell F.offers (FiniteMenu.Global.sized_at n)) G

end
end SFM.Prior.Control.Receipts
