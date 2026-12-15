module

public import SFM.PriorOrdinaryRank
public import SFM.RestrictionAuditStore
public import SFM.RestrictionAuditGuardIdle

/-!
# Public changes with no conditioning

A deterministic update takes one observation step. It preserves the
posterior and paid addresses, registers the current exclusions and
advances the clock. The auxiliary annotations on the proposal may
record a quiet visit, a graph sweep, or a closing cause.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}

variable {I J B : Type} [Fintype ι] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}

variable {s : Scale} {π : Input n ι} {u : Node T ι H} {A : Review T ι H}
    {q : Proposal T ι B H M}

variable {D : Task T ι H} {g : Ground n} {t : ℕ} {l : Tape I B}

def jump (u : Node T ι H) (a : Stage ι H) : Proposal T ι B H M where
  plan := Plan.single u (.check (fun _ => true)) [] ∅
    (fun _ _ => {u.data with stage := a})

structure Silent (u : Node T ι H) (a : Stage ι H) (q : Proposal T ι B H M) : Prop where
  exact : q.plan = (jump u a).plan
  free : q.test = 0 ∧ q.installed = 0 ∧ q.reset = 0
  local_only : ¬q.permanent
  no_alarm : ∀ i l, ¬q.alarm i l

structure Unchanged (u v : Node T ι H) (a : Stage ι H) : Prop where
  stage : v.data.stage = a
  posted_eq : posted v = posted u
  paid : v.paid = u.paid
  weight : v.weight = u.weight

variable {a : Stage ι H}

omit [Fintype ι] in
theorem silent (u : Node T ι H) (a : Stage ι H) : Silent u a (jump (B := B) (M := M) u a) :=
  ⟨rfl,⟨rfl,rfl,rfl⟩,id,fun _ _ => id⟩

namespace Silent
variable (h : Silent u a q)
include h

omit [Fintype ι] in
theorem length : q.plan.length = 1 := by rw [h.exact]; rfl

omit [Fintype ι] in
theorem first : q.plan.first u = .check (fun _ => true) := by
  rw [h.exact]
  exact Plan.single_first _ _ _ _ _

omit [Fintype ι] in
theorem price (s : Scale) (hb : ¬begins u) : q.price s u = 0 := by
  simp [Proposal.price,h.free.1,h.free.2.1,h.free.2.2,billed,flag,hb]

theorem update (hu : u.positive) (hs : q.supports π u l) :
    Unchanged u (q.finish π u l) a := by
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp (hs.1.trans h.length)
  let d := {u.data with stage := a}
  let r := store (R := Reply I) (B := B) (S := M.Label) u d
  have he : q.plan.finish (Program.P M) π.sample u [e] =
      r.advance (Program.P M) π.sample e := by
    rw [Plan.finish_one]
    simp only [Plan.after,h.first]
    rw [h.exact]
    rfl
  have hp : (q.plan.finish (Program.P M) π.sample u [e]).positive := hs.2
  rw [he] at hp
  have he' := store_only u d (Program.P M) π hu hp
  subst e
  rw [store_weight] at he
  have hw : Unchanged u (q.plan.finish (Program.P M) π.sample u [.inr (.inl true)]) a := by
    rw [he]
    exact ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨hw.stage,hw.posted_eq,hw.paid,hw.weight⟩

end Silent

namespace Unchanged
variable {v : Node T ι H} (h : Unchanged u v a)
include h

theorem rows (hu : u.positive) (hv : v.positive) : v.rows hv = u.rows hu := by
  unfold State.rows
  simp only [State.mass,h.weight]

theorem solution (hsol : solution s π u (output v)) :
    solution s π v (output v) := by
  intro hv
  have hu : u.positive := by simpa only [State.positive,State.mass,h.weight] using hv
  obtain ⟨G,hh,hg⟩ := hsol hu
  exact ⟨G,by rwa [h.rows hu hv],fun i hi => hg i (by rwa [← h.weight])⟩

end Unchanged

variable [Fintype I]

theorem zero_risk (q : Proposal T ι B H M) (π : Input n ι) (u : Node T ι H)
    (hu : u.positive) (ha : ∀ i l, ¬ q.alarm i l) : q.risk π u hu ≤ failure n := by
  simp only [Proposal.risk, Movement.avg, flag, ite_eq_right (ha _ _), mul_zero, sum_const_zero]
  unfold failure
  positivity

omit [Fintype I] in
theorem pass_if {u : Node T ι H} (p : Batch T ι B H M)
    (hl : l.length = 1) (i : ι)
    (hi : 0 < (p.last (Program.P M) π.sample u l).weight i)
    (hf : ¬ (p.first u).fault i) : p.passes u l := by
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp hl
  rw [Plan.last_one] at hi
  change 0 < u.weight i * (p.first u).prob (Program.P M) π.sample i e at hi
  rw [Plan.passes_cons (Program.P M) π.sample]
  refine ⟨?_,trivial⟩
  by_contra he
  have hh := (p.first u).nonneg (Program.P M) π.sample i e
  exact hf (Action.fault_of_false (Program.P M) π.sample _ i e
    (hh.lt_of_ne (by rintro h; rw [← h,mul_zero] at hi; exact hi.false)) he)

theorem Silent.admissible (h : Silent u a q) (A : Review T ι H)
    (s : Scale) (π : Input n ι) (hu : u.positive) : Admissible A s π u hu q := by
  have hn := A.hn
  refine ⟨h.length.trans_le (one_le_pow₀ (by omega)),fun _ => h.length,
    fun hp => (h.local_only hp).elim,zero_risk q π u hu h.no_alarm,?_,
    fun ht => ((h.free.1 ▸ ht : (0:ℝ) < 0).false).elim⟩
  intro l hl i hi _ _ _
  exact pass_if q.plan (hl.trans h.length) i hi (by rw [h.first]; simp [Action.fault])

end
end SFM.Prior.Control
