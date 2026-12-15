module

public import SFM.PriorBoardInvariant

/-!
# Local checks on a proposal

The gain, error and affordability tests depend on the current proposal.
The next-state requirements quantify over all complete words of positive
weight. In particular a virtual failure does not waive the bill.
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


structure Admissible (A : Review T ι H) (s : Scale) (π : Input n ι)
    (u : Node T ι H) (hu : u.positive) (q : Proposal T ι B H M) : Prop where
  small : q.plan.length ≤ n^50
  done : (countdown s A.hn A.rank).done u → q.plan.length = 1
  eligible : q.permanent → Ordinary.Eligible s (target π) u hu q.plan
  risk : q.risk π u hu ≤ failure n
  allowed : ∀ l : Tape I B, l.length = q.plan.length → ∀ i,
    0 < (q.plan.last (M.exactProblem IsSubmodular) π.sample u l).weight i →
    ¬FilterBirth.atNode (bits (target π)) Sum.inl s n (source T ι H) u i →
    ¬q.alarm i l → (q.permanent → ¬(q.plan.first u).fault i) → q.plan.passes u l
  earns : 0 < q.test → s.p 64 / s.n * q.test ≤ q.gain π s u hu

structure Accepted (A : Review T ι H) (s : Scale) (π : Input n ι)
    (u : Node T ι H) (q : Proposal T ι B H M) (l : Tape I B) : Prop where
  legal : Legal s π (q.finish π u l)
  extra : A.extra (q.finish π u l)
  stays : alive s u → q.plan.passes u l → alive s (q.finish π u l)
  time : (countdown s A.hn A.rank).progress u (q.finish π u l)
  nested : Continues (fun _ => q.leaving) u (q.finish π u l)
  dimension_le : dimension (q.finish π u l) + (if q.permanent then 1 else 0) ≤ dimension u
  cost : posted (q.finish π u l) ≤ posted u + q.price s u

structure Correct (A : Review T ι H) (s : Scale) (π : Input n ι)
    (u : Node T ι H) (hu : u.positive) (q : Proposal T ι B H M) : Prop where
  launch : Admissible A s π u hu q
  after : ∀ l : Tape I B, q.supports π u l → Accepted A s π u q l

omit [Fintype I] in
theorem Accepted.invariant {t : ℕ} {l : Tape I B} (h : Accepted A s π u q l)
    (hv : A.invariant s π t u) (hw : l.length ≤ n^50) :
    A.invariant s π (t + l.length) (q.finish π u l) :=
  (countdown s A.hn A.rank).update T (A.live s π) hv hw h.time
    ⟨q.dated_next s π u hv.1.1 l h.legal,h.legal,h.extra⟩

omit [Fintype I] in
theorem Accepted.charge {l : Tape I B} (h : Accepted A s π u q l) :
    (dimension (q.finish π u l) : ℝ) ≤
      (dimension u : ℝ) + -flag (fun _ : Unit => q.permanent) () := by
  have he := h.dimension_le
  by_cases hp : q.permanent
  · simp only [hp,ite_true] at he
    have hh : (dimension (q.finish π u l) : ℝ) + 1 ≤ dimension u := by exact_mod_cast he
    simp only [flag,hp,ite_true]
    linarith
  · simp only [hp,ite_false,add_zero] at he
    simpa only [flag,hp,ite_false,neg_zero,add_zero] using (Nat.cast_le (α := ℝ)).mpr he

namespace Program
variable {F : Program T ι B H M}

/-- A table of choices need be certified only on valid states. -/
structure Valid (F : Program T ι B H M) (A : Review T ι H) (s : Scale) (π : Input n ι) : Prop where
  start : A.clean s π 0 (State.initial π (blank T ι H))
  offer : ∀ t < T, ∀ u, A.invariant s π t u → ∀ hu : u.positive, Correct A s π u hu (F u)

namespace Valid
variable (v : F.Valid A s π)
include v

theorem maintains :
    (F.run π).maintains (M.exactProblem IsSubmodular) π.sample False (A.invariant s π) T := by
  intro t ht r hi hr
  have hc := v.offer t ht r hi hr
  refine ⟨(countdown s A.hn A.rank).fits T (A.live s π) ht hi hc.launch.done hc.launch.small, ?_⟩
  intro l hl _ hp
  exact (hc.after l ⟨hl,hp⟩).invariant hi (hl.trans_le hc.launch.small)

theorem survives :
    (F.run π).maintains (M.exactProblem IsSubmodular) π.sample True (A.clean s π) T := by
  intro t ht r hi hr
  have hc := v.offer t ht r hi.1 hr
  obtain ⟨hw,hs⟩ := v.maintains t ht r hi.1 hr
  refine ⟨hw, ?_⟩
  intro l hl hk hp
  exact ⟨hs l hl (fun f => f.elim) hp, (hc.after l ⟨hl,hp⟩).stays hi.2 (hk trivial)⟩

theorem ordered :
    Ordered (M.exactProblem IsSubmodular) (F.run π) π (A.invariant s π)
      (fun u => (F u).leaving) := by
  refine ⟨F.stores π,v.start.1,v.maintains,?_,?_⟩
  · intro r hr _
    exact Legal.no_tag s π r hr.1.2.1 ((countdown s A.hn A.rank).final T (A.live s π) hr)
  · intro t ht r hi hr l hl hp
    exact ((v.offer t ht r hi hr).after l ⟨hl,hp⟩).nested

end Valid
end Program

end
end SFM.Prior.Control
