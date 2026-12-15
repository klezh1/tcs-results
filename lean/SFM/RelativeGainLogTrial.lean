module
public import SFM.RelativeGainPlanLog
public import SFM.PriorProposal

/-!
# A deterministic plan as a trial on a live controller node

The gain of a deterministic log is a lower bound on the gain charged
to its universal plan. The number of signals is zero.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset InformationCost RelativeGain FiniteMenu RestrictionAudit
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι Y : Type} [Fintype ι] {H : Ground n → Type}
    (M : FiniteMenu.Global n) (π : Input n ι) (B : Type) [Fintype B]
    (s : Budget.Scale) (u : Node T ι H) (hu : u.positive) {d : ℕ}
    (t : Transfer.Plan (SetAt n) (Reply M.I) Y d)
    (hd : 1 ≤ d) (hcap : (d:ℝ) ≤ s.n^2) (hlen : d+1 ≤ n^50)

def logTrial : TrialAt M π.sample B s u :=
  Candidate.physical (M.observation.exactProblem IsSubmodular) π.sample B s (n^50)
    u hu (asPolicy u.paid t) ∅ d le_rfl hd hcap hlen

theorem logTrial_allowance :
    (testsAt M π.sample B s u hu).allowance (logTrial M π B s u hu t hd hcap hlen) = d := rfl

theorem logTrial_gain :
    FilterTail.drop (u.rows hu) (labelsAt π.sample)
      ((source T ι H).words (labelsAt π.sample) s n T u) (s.p (-960000)) s.n
      (fun i => planLog (π.sample i).val u.paid t) ≤
    (testsAt M π.sample B s u hu).gain (logTrial M π B s u hu t hd hcap hlen) :=
  Physical.log_gain (F := M.target) (h := u.paid) (B := B) IsSubmodular π.sample t
    u.weight ∅ (fun _ _ _ _ => ()) hu.1 (u.rows hu)
    (fun i hi => (u.support hu i).mp hi)
    (labelsAt π.sample) ((source T ι H).words (labelsAt π.sample) s n T u)
    (s.positive _) (zero_lt_one.trans_le s.one_le)

end
end SFM.Prior.Control
