module

public import SFM.InformationCostProbeQuiet
public import SFM.InformationCostProbeDecision
public import SFM.PriorRoute

/-!
# A quiet sampling boundary enters the exclusion procedure

The exclusion certificate uses the pre-transition view. The next
epoch record differs only by the forecast losses, ledger update,
and change of phase.
-/

@[expose] public section
namespace SFM.Prior.Control.Probe
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T t : ℕ} {ι : Type} [Fintype ι] {s : Scale}
    {G : Grid s n} {C : Ground n → Type} {g : Ground n}
    {B : Type} [Fintype B] {M : FiniteMenu.Global n}
    {π : Input n ι} {u : Desk T G ι C} {b : ℕ} {E : Epoch g ι}
    {f : File s G ι C g} {D : Task T ι (File s G ι C)}

    {V : CenterUpdate.Host.Epoch s n (Index g.size) (Index n) ι}
    {U : V.Standard} {S : SetAt n} {hu : u.positive}

local notation "q₁" => first M.observation B π hu b E f (loss π U S)

theorem first_route (hi : (D.review s π).invariant s π t u)
    (hk : D.key = priority π) (h : u.data.stage = .work g b E f)
    (hp : f.pending) (hq : Nonempty (Check M π hu U S))
    (record : ∀ l, (q₁).supports π u l →
      Unchanged u ((q₁).finish π u l) (stage π hu b E f (loss π U S)) →
      D.record ((q₁).finish π u l)) :
    Route D π M.target u hu q₁ := by
  refine ⟨first_correct hi hk h hp record,first_registers h,?_,
    first_filter h hp rfl,fun hh => False.elim hh,fun _ _ => hq⟩
  apply Restart.stays
  intro l hl
  exact Or.inl (by rw [Control.check,(first_silent.update hu hl).stage,stage]; trivial)

end
end SFM.Prior.Control.Probe
