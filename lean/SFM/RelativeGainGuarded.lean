module
public import SFM.RelativeGainGuardQuery
public import SFM.PriorBoardReview
public import SFM.FiniteMenuGlobal

/-!
# Deterministic guarded setup as an admissible proposal

The row probability of the final alarm gives its full contribution to
the host union bound. The posted installation and reset charges do not
affect this probability.
-/

@[expose] public section
namespace SFM.Prior.Control.Proposal
open Finset InformationCost RestrictionAudit Movement
open RelativeGain.Guard
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι B Z : Type} [Fintype ι] [Fintype B] {H : Ground n → Type}
    (M : FiniteMenu.Global n) (π : Input n ι) {s : Budget.Scale} (u : Node T ι H)
    {A : Review T ι H} (y : SetAt n)
    (bad : Alarm ι (SetAt n) (Reply M.I) Z) {d : ℕ}
    (p : Transfer.Plan (SetAt n) (Reply M.I) Z d)
    (r : Reply M.I) (backup : Board T ι H)
    (next : Continue ι (SetAt n) (Reply M.I) B Z (Board T ι H))
    (fee refill : ℝ)

def guarded : Proposal T ι B H M.observation where
  plan := stage M.observation.Label B y bad p r backup next
  alarm i _ := sign_alarm IsSubmodular π.sample bad p u.paid i
  installed := fee
  reset := refill

private theorem prior_risk {I J : Type} [Fintype I] {N : Kernels.Menu (SetAt n) I J}
    (a : Proposal T ι B H N) (hu : u.positive) (E : ι → Prop)
    (h : a.alarm = fun i _ => E i) :
    a.risk π u hu = prob (u.rows hu).p E := by
  unfold risk
  rw [h]
  exact (trial_rows (N.exactProblem IsSubmodular) π.sample a.plan.pilot a.plan.localState
    u.paid (u.rows hu) a.plan.length).probability E

theorem guarded_risk (hu : u.positive) :
    (guarded M π u y bad p r backup next fee refill).risk π u hu =
      prob (u.rows hu).p (sign_alarm IsSubmodular π.sample bad p u.paid) := by
  exact prior_risk π u _ hu _ rfl

theorem guarded_admissible (hu : u.positive)
    (hlive : ¬ (countdown s A.hn A.rank).done u) (hd : d+1 ≤ n^50)
    (hr : ∀ i, 0 < u.weight i → r = FiniteMenu.observe M.target (π.sample i).val u.paid)
    (hb : prob (u.rows hu).p (sign_alarm IsSubmodular π.sample bad p u.paid) ≤ failure n) :
    Admissible A s π u hu (guarded M π u y bad p r backup next fee refill) := by
  refine ⟨hd,fun h => (hlive h).elim,fun h => False.elim h,
    (guarded_risk M π u y bad p r backup next fee refill hu).trans_le hb,?_,
    fun h => (lt_irrefl (0:ℝ) h).elim⟩
  intro l hl i hi _ ha _
  exact (sign_completed IsSubmodular π.sample B y bad p r backup next u hu hr l hl
    (i := i) hi).2.2.2.1.mpr ha

variable (q : SetAt n) (k : Reply M.I → Transfer.Plan (SetAt n) (Reply M.I) Z d)

theorem guarded_admissible_query (hu : u.positive)
    (hlive : ¬ (countdown s A.hn A.rank).done u) (hd : d+2 ≤ n^50)
    (hb : prob (u.rows hu).p (sign_alarm IsSubmodular π.sample bad (.query q k) u.paid) ≤
      failure n) :
    Admissible A s π u hu (guarded M π u y bad (.query q k) r backup next fee refill) := by
  refine ⟨hd,fun h => (hlive h).elim,fun h => False.elim h,
    (guarded_risk M π u y bad (.query q k) r backup next fee refill hu).trans_le hb,?_,
    fun h => (lt_irrefl (0:ℝ) h).elim⟩
  intro l hl i hi _ ha _
  exact (sign_completed_query IsSubmodular π.sample B y bad q k r backup next u hu l hl
    (i := i) hi).2.2.2.1.mpr ha

end
end SFM.Prior.Control.Proposal
