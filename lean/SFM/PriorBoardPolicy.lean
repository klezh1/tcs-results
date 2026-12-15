module

public import SFM.PriorBoardReview

/-!
# The per-prior query guarantee for an audited controller

The policy may be chosen separately for each prior. The sign and coin
menu, the hard depth, and the observation limit are determined first.
The only path averages below concern births, accumulated insertions,
and the resets charged on actual visits.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}

variable {I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}

variable {s : Scale} {π : Input n ι} {u : Node T ι H} {A : Review T ι H}
    {q : Proposal T ι B H M}

namespace Program
variable (F : Program T ι B H M) (π : Input n ι)

abbrev P (M : Kernels.Menu (SetAt n) I J) := M.exactProblem IsSubmodular
abbrev paths := histories (P M) (F.run π) π
abbrev calendar := clock (P M) (F.run π) π (fun u => (F u).leaving)
def epochs := ∑ e, prob (F.paths π).μ.p ((F.calendar π).begun T e)
abbrev omitted := (F.run π).erased (P M) π (blank T ι H) T (source T ι H)
abbrev average := (F.run π).expected (P M) π (blank T ι H) T

namespace Valid
variable {F π} (v : F.Valid A s π) {C d : ℕ}
include v

theorem charges :
    (F.run π).increments (P M) π (A.invariant s π) posted (F.meter.price s) T := by
  intro t ht r hi hr l hl hp
  exact ((v.offer t ht r hi hr).after l ⟨hl,hp⟩).cost

theorem errors (bounds : Bounds s (Index n) n C (horizon (Index n) T)) (ht : T = duration n) :
    prob (F.paths π).μ.p (((F.run π).rule (P M) π.sample).rejected (P M) π
      (.ready (blank T ι H))) ≤ 1 / 20 + s.p (-32) := by
  refine (F.run π).guard_bound (P M) π (blank T ι H) (source T ι H) s (target π)
    (A.invariant s π) (fun r => (F r).permanent) dimension (fun r => (F r).alarm)
    bounds v.start.1 v.maintains (F.stores π) bounds.actual.symm.le ?_ ?_
    (δ := failure n) (by unfold failure; positivity)
    (ht ▸ failure_le A.hn) ?_ ?_
  · intro t h r hi hr l hl hp
    exact ((v.offer t h r hi hr).after l ⟨hl,hp⟩).charge
  · intro t h r hi hr hsel
    exact (v.offer t h r hi hr).launch.eligible hsel
  · intro t h r hi hr
    exact (v.offer t h r hi hr).launch.risk
  · intro t h r hi hr
    exact (v.offer t h r hi hr).launch.allowed

theorem births : F.average π F.meter.birth ≤ F.epochs π :=
  births_funded _ _ _ _ v.ordered (fun _ _ _ h => h.1.1)

theorem accounts (bounds : Bounds s (Index n) n C (horizon (Index n) T))
    (hc : Feedback s (F.epochs π) (F.omitted π))
    (hi : F.average π F.meter.installed ≤ s.p 63776000)
    (hr : F.average π F.meter.reset ≤ s.p 34624000) :
    ∃ a : Accounts s, F.average π (F.meter.price s) = a.total := by
  refine (F.run π).accounts (P M) π (blank T ι H) F.meter s T (source T ι H) (target π)
    (A.invariant s π) bounds v.start.1 v.maintains (F.stores π) ?_ hc v.births hi hr
  intro t h r hj hv hq
  exact (v.offer t h r hj hv).launch.earns hq

open Kernels
theorem policy (bounds : Bounds s (Index n) n C (horizon (Index n) T)) (ht : T = duration n)
    (hd : s.p 63999967 ≤ d)
    (hc : Feedback s (F.epochs π) (F.omitted π))
    (hi : F.average π F.meter.installed ≤ s.p 63776000)
    (hr : F.average π F.meter.reset ≤ s.p 34624000) :
    ∃ (m : ℕ) (μ : Law (Policy (SetAt n) (Reply I) (SetAt n) M.Label [] d T) (Fin m)),
      4 / 5 ≤ μ.mean (fun p => π.mean (fun y => chance (P M) (P M).prob y p)) := by
  refine (F.run π).policy_at (P M) π (blank T ι H) s T (A.invariant s π) (A.clean s π)
    posted (F.meter.price s) hd v.start.1 v.start v.maintains v.survives (le_refl 0)
    v.charges (fun _ h _ => h.1.2.1.balance) ?_ (v.accounts bounds hc hi hr)
    (v.errors bounds ht)
  intro r h hj hp he
  exact Legal.returns s π r h.1.2.1 ((countdown s A.hn A.rank).final T (A.live s π) h)
    hj.2 he hp

end Valid
end Program

end
end SFM.Prior.Control
