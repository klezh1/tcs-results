module

public import SFM.PriorProposal
public import SFM.InformationCostBoard

/-!
# Safety at the boundary of a batch

A failed check can lead to an absorbing state. On a clean path that
state is possible only at budget exhaustion. A solution records one
public set which is correct on all the retained positive rows.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}

variable {I J B : Type} [Fintype ι] [Fintype B]
    {M : Kernels.Menu (SetAt n) I J}

variable (s : Scale) (π : Input n ι) (u : Node T ι H)

def solution (a : SetAt n) : Prop :=
  ∀ hu : u.positive, ∃ G : ι → Prop,
    prob (u.rows hu).p (fun i => ¬ G i) ≤ s.p (-31360000) ∧
      ∀ i, 0 < u.weight i → G i → IsMinimizer (π.sample i).val a

def alive : Prop := posted u < s.p 63999968 → u.data.stage ≠ .failed

/-- The correctness and coverage obligations for completed actions. -/
structure Legal : Prop where
  balance : (u.paid.length : ℝ) ≤ posted u
  exhausted : s.p 63999968 ≤ posted u → stopped u
  terminal : ∀ a, u.data.stage = .answer a → solution s π u a
  retained : ∀ g, u.data.stage = .openGround g ∨ u.data.stage = .setup g →
    g.Valid u.weight (target π)
  work : ∀ g b E d, u.data.stage = .work g b E d →
    b < u.data.past.time ∧ g.Valid u.weight (target π) ∧ E.Valid (target π) u.weight

theorem initial_legal : Legal s π (State.initial π (blank T ι H)) := by
  refine ⟨by simp [posted, State.initial, blank],?_,?_,?_,?_⟩
  · exact fun he => ((s.positive 63999968).not_ge he).elim
  · intro a h
    cases h
  · intro g h
    rcases h with h|h
    · change Stage.openGround (Ground.start n) = Stage.openGround g at h
      cases h
      exact Ground.start_valid _ _
    · cases h
  · intro g b E d h
    cases h

theorem exact_solution (a : SetAt n)
    (h : ∀ i, 0 < u.weight i → IsMinimizer (π.sample i).val a) : solution s π u a :=
  fun _ => ⟨fun _ => True,by simpa [prob,flag] using s.nn (-31360000),fun i hi _ => h i hi⟩

theorem retained_solution {g : Ground n} (E : Epoch g ι) (hu : u.positive)
    (h : g.Valid u.weight (target π)) (he : E.Valid (target π) u.weight)
    (ha : E.admitted (u.rows hu) s) (hz : E.live.size = 0) :
    solution s π u (expand E.restriction.labels ∅) :=
  fun _ => ⟨E.keep, (E.excluded (u.rows hu)).trans_le ha,
    E.solved (fun i => (π.sample i).val) he h hz⟩

theorem Legal.no_tag (h : Legal s π u) (hd : stopped u ∨ s.p 63999968 ≤ posted u) :
    ¬enabled u := by
  have ht : stopped u := hd.elim id h.exhausted
  unfold stopped at ht
  unfold enabled
  cases he : u.data.stage <;> simp_all

theorem Legal.returns (h : Legal s π u) (hd : stopped u ∨ s.p 63999968 ≤ posted u)
    (ha : alive s u) (hp : posted u < s.p 63999968) :
    solution s π u (output u) := by
  have ht := hd.resolve_right hp.not_ge
  have hc := ha hp
  unfold stopped at ht
  unfold output
  cases he : u.data.stage with
  | answer a => exact h.terminal _ he
  | _ => simp_all

theorem Legal.tag (h : Legal s π u) : (tagAt u).val ≤ u.data.past.time + 1 := by
  unfold tagAt
  cases he : u.data.stage with
  | work g b E d =>
    have hw := (h.work g b E d he).1
    exact (min_le_left _ _).trans (by omega)
  | setup => exact min_le_left _ _
  | _ => exact Nat.zero_le _

namespace Proposal
variable (q : Proposal T ι B H M)

theorem dated_next {t : ℕ} (hd : dated t u) (l : Tape I B)
    (hf : Legal s π (q.finish π u l)) : dated (t+l.length) (q.finish π u l) := by
  have ht : (q.finish π u l).data.past.time = t + l.length :=
    (q.time π u l).trans (by rw [hd.1])
  refine ⟨ht,by simpa only [ht] using hf.tag,?_⟩
  intro j _
  rw [q.past]
  simp only [Memory.extend,hd.1]
  split
  · next hj => exact hd.2.2 _ hj
  split
  · next hj => exact hj.symm ▸ hd.2.1
  exact Nat.zero_le _

end Proposal

structure Review (T : ℕ) (ι : Type) (H : Ground n → Type) where
  hn : 2 ≤ n
  rank : Node T ι H → ℕ
  extra : Node T ι H → Prop

namespace Review
variable (A : Review T ι H)

def live (t : ℕ) (r : Node T ι H) := dated t r ∧ Legal s π r ∧ A.extra r

def invariant := (countdown s A.hn A.rank).valid T (A.live s π)

def clean (t : ℕ) (r : Node T ι H) := A.invariant s π t r ∧ alive s r

theorem init (hs : s.n = n) (ht : T = duration n)
    (he : A.extra (State.initial π (blank T ι H)))
    (hr : A.rank (State.initial π (blank T ι H)) ≤ n^30) :
    A.clean s π 0 (State.initial π (blank T ι H)) := by
  refine ⟨⟨⟨dated_blank π,initial_legal s π,he⟩,Or.inr ?_⟩,fun _ h => by cases h⟩
  rw [Nat.cast_zero,zero_add]
  exact room hs A.hn ht _ _ hr rfl

end Review
end
end SFM.Prior.Control
