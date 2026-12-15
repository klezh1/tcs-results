module

public import SFM.PriorFrozenCalibrate
public import SFM.FiniteMenuLedgerPacket

/-!
# Using common phases at an actual station

The calibration ledger must be serviced only on words that agree with
the previously certified shifts. The support of the modified law
enforces this requirement. The claims on each surviving row are the
same ones used at first installation.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section
open LiveProgress.Reset
variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u v : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)
variable {h : Large s n} (J : Archive G π M h)
  {l : List (SetAt n)} {r : Reply M.I}
  (hf : R.Purchase (front T G C π h) (3/16) l)

namespace Station.FrontLaw
variable {R hf} (D : R.FrontLaw l r) (B : D.Pilots hf) (Z : D.Bill hf)

variable (old : (R.design h).Cell → Option (Fin M.letters))

def Reissues :=
  ∀ (w : D.Word hf), FiniteMenu.Batch.fixed old w.2.1 → ∀ (m : List (SetAt n)) (q : Finset ι),
    l ++ u.paid ⊆ m → Z.fixed w ⊆ m → q ⊆ D.ν.support →
    (∀ i ∈ q, ¬ B.trials.bad w i) →
    Design.Funded R.center.projection.active (fun i => (π.sample i).val)
      E.restriction.labels m q (Z.pool w) →
    J.held R.picture m q

theorem reissue (stored : B.usable old) (service : D.Reissues J B Z old) : ReadyWord (J.part T C) D := by
  refine ⟨D.Code hf,(B.renew stored Z).law,(B.complete Z).bad,Z.asks,
    ?_,fun z hz => ⟨Z.cost z,?_⟩⟩
  · intro i hi
    apply (B.renew_risk stored Z h (R.entry_card h) i hi).trans
    exact div_le_div_of_nonneg_left (show 0 ≤ failure n by unfold failure; positivity)
      (by norm_num) (by norm_num)
  intro v _ uniform hl hp good
  apply (J.now R).mpr
  intro live
  let q := retainedRows v E
  let μ : SlabSlack.Law ι := ⟨q,fun _ => (q.card:ℝ)⁻¹,fun _ _ => by positivity,by
    rw [sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (card_pos.mpr live).ne')⟩
  have read : LiveProgress.Reply μ (fun i => (π.sample i).val) M.target v.paid :=
    ⟨uniform.choose,fun i hi => (uniform.choose_spec i ((retained_mem i).mp hi).1).symm⟩
  have clear (i : ι) (hi : i ∈ μ.support) :
      i ∈ D.ν.support ∧ ¬(B.complete Z).bad z i :=
    good i ((retained_mem i).mp hi).1 ((retained_mem i).mp hi).2
  obtain ⟨fixed,win,funded⟩ := B.equipped Z z hp read (fun i hi => (clear i hi).2)
  exact service z.1 (B.renew_keeps stored Z hz) v.paid q hl fixed (fun i hi => (clear i hi).1) win funded

end Station.FrontLaw

namespace Archive

theorem renew (hM : M.Ready)
    (pack : ∀ r, ∀ D : R.FrontLaw l r,
      ∀ B : D.Pilots hf, ∃ (old : (R.design h).Cell → Option (Fin M.letters)) (Z : D.Bill hf),
        B.usable old ∧ D.Reissues J B Z old) :
    R.Supplement (J.part T C) l := by
  apply R.supplement_of_ready _ _ (J.vacant R)
  intro r D
  obtain ⟨B⟩ := D.pilots hf hM
  obtain ⟨old,Z,hold,hZ⟩ := pack r D B
  exact D.reissue J B Z old hold hZ

end Archive
end
end SFM.Prior.Control

