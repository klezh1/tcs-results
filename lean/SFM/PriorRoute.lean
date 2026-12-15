module

public import SFM.PriorFile
public import SFM.PriorOrdinaryMove
public import SFM.InformationCostBoardFeedback
public import SFM.EpochCountsRestart

/-!
# Local construction of a prior policy

At a valid public boundary choose just the next proposal, with no
reference to subsequent schedules or payoffs. The timestamp in the
boundary data makes these choices unambiguous even when witnesses of
reachability differ.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}

variable {I J B : Type} [Fintype I] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J} {K : Finset (Kernels.Form (SetAt n))}
    {A : Task T ι (File s G ι C)} {π : Input n ι} {t : ℕ}
    {u : Desk T G ι C} {hu : u.positive}
    {q : Proposal T ι B (File s G ι C) M}

structure Route (A : Task T ι (File s G ι C)) (π : Input n ι)
    (K : Finset (Kernels.Form (SetAt n)))
    (u : Desk T G ι C) (hu : u.positive) (q : Proposal T ι B (File s G ι C) M) : Prop where
  correct : Correct (A.review s π) s π u hu q
  counts : Instructions (File.records G ι C) π u hu q
  restart : Restart (File.records G ι C) π u hu q
  graph : (File.view G ι C).Local s π (fun _ => q.forecast) u hu q
  stable : q.sweeping → ∀ g b E d, u.data.stage = .work g b E d →
    Program.Drift s π (File.view G ι C) u hu d
  quiet : enabled u → q.first →
    Nonempty (SlabVisit (fun i => (π.sample i).val) (bits (target π))
      (source T ι (File s G ι C)) K s n T (s.p (-960000)) u hu q.forecast)

abbrev HasRoute (B : Type) [Fintype B] (M : Kernels.Menu (SetAt n) I J)
    (A : Task T ι (File s G ι C)) (π : Input n ι) (K : Finset (Kernels.Form (SetAt n)))
    (u : Desk T G ι C) (hu : u.positive) :=
  ∃ q : Proposal T ι B (File s G ι C) M, Route A π K u hu q

def Routes (B : Type) [Fintype B] (M : Kernels.Menu (SetAt n) I J)
    (A : Task T ι (File s G ι C)) (π : Input n ι) (K : Finset (Kernels.Form (SetAt n))) :=
  ∀ t < T, ∀ u, (A.review s π).invariant s π t u →
    ∀ hu : u.positive, HasRoute B M A π K u hu

def selects (B : Type) [Fintype B] (M : Kernels.Menu (SetAt n) I J)
    (A : Task T ι (File s G ι C)) (π : Input n ι) (K : Finset (Kernels.Form (SetAt n))) :
    Program T ι B (File s G ι C) M :=
  fun v => if h : ∃ r : Proposal T ι B (File s G ι C) M, ∀ hv : v.positive, Route A π K v hv r
    then h.choose else jump v .failed

theorem Routes.at_node (h : Routes B M A π K) (ht : t < T)
    (hi : (A.review s π).invariant s π t u) (hu : u.positive) :
    Route A π K u hu (selects B M A π K u) := by
  obtain ⟨q,hq⟩ := h t ht u hi hu
  have hw : ∃ r : Proposal T ι B (File s G ι C) M, ∀ hv : u.positive, Route A π K u hv r :=
    ⟨q,fun _ => hq⟩
  rw [selects,dite_eq_left hw]
  exact hw.choose_spec hu

theorem Routes.install (h : Routes B M A π K) (hs : s.n = n) (ht : T = duration n) :
    let F := selects B M A π K
    let R := A.review s π
    F.Valid R s π ∧ F.Records R π (File.records G ι C) ∧ F.Restarts R π (File.records G ι C) ∧
    F.Filtered R s π (File.view G ι C) (fun u => (F u).forecast) ∧
    F.PassesDrift R s π (File.view G ι C) ∧ F.Forecasts R s π K := by
  dsimp only
  refine ⟨⟨(A.review s π).init s π hs ht (by trivial) (A.limit _ _ _),
    fun _ hw _ hi hu => (h.at_node hw hi hu).correct⟩,
    fun _ hw _ hi hu => (h.at_node hw hi hu).counts,
    fun _ hw _ hi hu => (h.at_node hw hi hu).restart,?_,
    fun _ hw _ hi hu => (h.at_node hw hi hu).stable,
    fun _ hw _ hu hi => (h.at_node hw hi hu).quiet⟩
  intro i hw v hi hv
  have hh := (h.at_node hw hi hv).graph
  refine ⟨hh.launch,?_⟩
  intro w h'
  have ha := hh.after w h'
  exact ⟨ha.enter,ha.move,ha.stay,ha.remove⟩

end
end SFM.Prior.Control
