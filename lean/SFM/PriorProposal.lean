module

public import SFM.PriorBoardTime
public import SFM.RestrictionAuditGuardRank
public import SFM.FiniteMenuPaddingLedger

/-!
# One proposal at a public state

The observation alphabet and all coin forms are fixed by the menu.
Only the pilot, its continuation, and the accounts charged at this
launch may depend on the prior. The chosen alarm is a predicate on
a row and the local transcript, never a choice of a future trajectory.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}

variable {I J B : Type} [Fintype ι] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}

abbrev Oracle (n : ℕ) := { f : SetAt n → ℝ // IsSubmodular f }
abbrev Input (n : ℕ) (ι : Type) [Fintype ι] := Kernels.Law (Oracle n) ι
abbrev Reply (I : Type) := Kernels.Menu.Signs I
abbrev Tape (I B : Type) := List (Letter (Reply I) B)
abbrev Batch (T : ℕ) (ι B : Type) [Fintype B] (H : Ground n → Type)
    (M : Kernels.Menu (SetAt n) I J) :=
  Plan ι (SetAt n) (Reply I) (SetAt n) B (Board T ι H) (Tape I B) M.Label
abbrev Routine (T : ℕ) (ι B : Type) [Fintype ι] [Fintype B] (H : Ground n → Type)
    (M : Kernels.Menu (SetAt n) I J) :=
  Macro ι (SetAt n) (Reply I) (SetAt n) B (Board T ι H) (Tape I B) M.Label

def target (π : Input n ι) (i : ι) : SetAt n :=
  designated (π.sample i).val

structure Proposal (T : ℕ) (ι B : Type) [Fintype B] (H : Ground n → Type)
    (M : Kernels.Menu (SetAt n) I J) where
  plan : Batch T ι B H M
  test : ℝ := 0
  installed : ℝ := 0
  reset : ℝ := 0
  permanent : Prop := False
  alarm : ι → Tape I B → Prop := fun _ _ => False
  leaving : Prop := False
  marking : Prop := False
  sweeping : Prop := False
  merging : Option (Index n × Index n) := none
  first : Prop := False
  forecast : ι → Prop := fun _ => False

abbrev Program (T : ℕ) (ι B : Type) [Fintype B] (H : Ground n → Type)
    (M : Kernels.Menu (SetAt n) I J) := Node T ι H → Proposal T ι B H M

namespace Proposal
variable (q : Proposal T ι B H M) (π : Input n ι) (s : Scale) (u : Node T ι H)

def price := q.test + s.p 1 * s.p 31999936 * billed u +
  s.p 1 * q.installed + s.p 1 * s.p 24277718 * q.reset

def main :=
  (source T ι H).attach (M.exactProblem IsSubmodular) π.sample write u q.plan

def finish (l : Tape I B) :=
  (q.main π u).finish (M.exactProblem IsSubmodular) π.sample u l

def supports (l : Tape I B) :=
  l.length = q.plan.length ∧ (q.finish π u l).positive

theorem past (l : Tape I B) :
    (q.finish π u l).data.past =
      u.data.past.extend (M.exactProblem IsSubmodular) π.sample 0 (tagAt u)
        (excluded u) u (q.main π u) l := rfl

theorem time (l : Tape I B) :
    (q.finish π u l).data.past.time = u.data.past.time + l.length := rfl

theorem paid (l : Tape I B) :
    (q.finish π u l).paid.length = u.paid.length + q.plan.calls u l :=
  q.plan.paid (M.exactProblem IsSubmodular) π.sample u l

variable [Fintype I]

def risk (hu : u.positive) :=
  let μ := trialLaw (M.exactProblem IsSubmodular) π.sample q.plan.pilot q.plan.localState
    u.paid (u.rows hu) q.plan.length
  Movement.avg μ (fun a => flag (q.alarm a.1) (List.ofFn a.2))

def gain (hu : u.positive) :=
  q.plan.gain (M.exactProblem IsSubmodular) π.sample u.paid (u.rows hu) (bits (target π))
    ((source T ι H).words (bits (target π)) s n T u) (s.p (-960000)) s.n

end Proposal

namespace Program
variable (F : Program T ι B H M) (π : Input n ι)

def meter : Macro.Meter ι (SetAt n) (Board T ι H) where
  test u := (F u).test
  birth := billed
  installed u := (F u).installed
  reset u := (F u).reset

def raw : Routine T ι B H M where
  offer u _ := (F u).plan
  result := output
  fallback := ∅

def run := (source T ι H).wrap (M.exactProblem IsSubmodular) π.sample F.raw write

theorem stores : (source T ι H).stores (M.exactProblem IsSubmodular) π.sample (F.run π)
    (blank T ι H) :=
  (source T ι H).wrap_stores _ _ F.raw write (fun _ _ => rfl) _ rfl

end Program

end
end SFM.Prior.Control
