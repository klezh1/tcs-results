module

public import SFM.RestrictionAuditRows
public import SFM.RestrictionAuditThresholds
public import SFM.LiveProgressGround

/-!
# Common supported replies at physical launch histories

Every positive posterior row gives the same menu reply on the current
paid list. Independent draws, signals and virtual guards can restrict
this set of rows. Only a fresh query changes the list and on that
event the observed letter is precisely the next common reply.
-/

@[expose] public section
namespace SFM.RestrictionAudit

open Finset Prior Kernels FiniteMenu LiveProgress
open scoped Classical
noncomputable section

variable {ι Q R B σ Ω A Y Code : Type} {S : List Q → Type}
  (P : Problem Ω Code Q A R Y S) (x : ι → Ω)

/-- The public prefix determines one reply for the whole positive fiber. -/
def Uniform (u : State ι Q σ) : Prop :=
  ∃ r, ∀ i, 0 < u.weight i → PolicyTrace.reply P (x i) u.paid = r

theorem initial_uniform [Fintype ι] (π : Law Ω ι) (z : σ) :
    Uniform P π.sample (State.initial π z) := by
  refine ⟨P.read [] P.start, fun i _ => ?_⟩
  exact congrArg (P.read []) (P.start_eq _)

variable [Fintype B]

theorem uniform_next {u : State ι Q σ} (h : Uniform P x u)
    (a : Decision ι Q R B σ S u) (e : Letter R B) :
    Uniform P x (a.advance P x e) := by
  obtain ⟨r,hr⟩ := h
  rcases a with ⟨a,k⟩
  have hp (i) (hi : 0 < u.weight i * a.prob P x i e) : 0 < u.weight i :=
    pos_of_mul_pos_left hi (a.nonneg P x i e)
  cases a with
  | ask q =>
    rcases e with t | b | j
    · refine ⟨t, fun i hi => ?_⟩
      change PolicyTrace.reply P (x i) (q :: u.paid) = t
      by_contra hn
      simp [Decision.advance, Action.prob, hn] at hi
    · exact ⟨r,fun i hi => by simp [Decision.advance, Action.prob] at hi⟩
    · exact ⟨r,fun i hi => by simp [Decision.advance, Action.prob] at hi⟩
  | _ => exact ⟨r,fun i hi => hr i (hp i hi)⟩

variable [Fintype ι]

theorem uniform_read (π : Law Ω ι) (F : Rule ι Q R Y B σ S) (z : σ) (l : List (Letter R B)) :
    Uniform P π.sample (F.read P π z l) := by
  induction l using List.reverseRecOn with
  | nil => exact initial_uniform P π z
  | append_singleton l e ih =>
    rw [Rule.read_snoc]
    exact uniform_next P π.sample ih _ e

variable [Fintype Q] (K : Finset (Form Q)) {legal : (Q → ℝ) → Prop}
  (v : ι → {f // legal f}) (u : State ι Q σ) (hu : u.positive)

theorem ready_reply (h : Uniform ((menu K).exactProblem legal) v u) (G : ι → Prop)
    (hg : 0 < Movement.prob (u.rows hu).p G) :
    Nonempty (Reply (supported (u.rows hu) G hg) (fun i => (v i).val) K u.paid) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨⟨r, fun i hi => ?_⟩⟩
  exact (hr i ((u.support hu i).mp ((mem_supported _ _ _ i).mp hi).2)).symm

end
end SFM.RestrictionAudit
