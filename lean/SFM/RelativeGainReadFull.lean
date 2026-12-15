module
public import SFM.RelativeGainReadRoute

/-!
# Cache payloads are released only on complete words

The bought-cache contract quantifies over successful cache outputs,
without a length premise on their transcripts. A partial word never
emits a payload. This is a public check and changes neither the pilot
nor any complete observation or risk.
-/

@[expose] public section
namespace SFM.Prior.Control.Refresh
open Finset Budget RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι]
    {s : Scale} {G : Grid s n} {C : Ground n → Type}
    {A : Task T ι (File s G ι C)} {π : Input n ι} {M : FiniteMenu.Global n}
    {u : Desk T G ι C} {g : Ground n}
    {k : ℕ} {X : Type*}

namespace Reading
variable (D : Reading ι M (C g) k X) (r : Reply M.I)
    (b : ℕ) (E : Epoch g ι) (f : File s G ι C g) (hu : u.positive)
    (K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store)
    (h : (f.registers.visit u.data.past.time (u.rows hu) E).Good (target π) b)


def full : CachePlan ι (Fin k) M (C g) :=
  {D.plan r with close := fun l z =>
    if l.length = (D.plan r).length then (D.plan r).close l z else none}

local notation "p₀" => (D.full r)
local notation "q₀" => (proposal p₀ b E f hu K h)

theorem full_offer (ho : f.registers.frozen.Open (target π))
    (hr : ∀ j, 0 < u.weight j → r = FiniteMenu.observe M.target (π.sample j).val u.paid)
    (hsafe : D.safe π u)
    (hq : (D.q:ℝ) ≤ fee π b u.data.past.time (u.rows hu) E f + reserved f) :
    Offer (π := π) p₀ b E f hu := by
  have hp := D.offer r b E f hu ho hr hsafe hq
  refine ⟨hp.length,hp.alarm,hp.calls,?_⟩
  intro l hl hv hs
  obtain ⟨c,hc⟩ := hp.success l hl hv hs
  refine ⟨c,?_⟩
  change (if l.length = (D.plan r).length then _ else none) = some c
  rw [ite_eq_left (show l.length = (D.plan r).length from hl)]
  exact hc

theorem full_output (hr : ∀ j, 0 < u.weight j →
      r = FiniteMenu.observe M.target (π.sample j).val u.paid)
    (l : Tape M.I (Fin k)) (c : C g) (hs : Saved p₀ b E f hu K h l c) :
    ∃ i a, D.Output (π := π) (u := u) ((q₀).finish π u l) c i a := by
  have hc := hs.outcome
  let w := (D.plan r).finish (M.observation.exactProblem IsSubmodular) π.sample u l
  change (if l.length = (D.plan r).length then w.data else none) = some c at hc
  split at hc
  · next hl =>
    obtain ⟨i,a,hi,he,hp,_,hw⟩ := D.completed r hu hr l hl hs.positive
    refine ⟨i,a,hi,Option.some.inj (hc.symm.trans he),hp,?_⟩
    intro j hj
    exact ⟨(hw j hj).1,(hw j hj).2.mp hs.passes⟩
  · cases hc

end Reading
end
end SFM.Prior.Control.Refresh
