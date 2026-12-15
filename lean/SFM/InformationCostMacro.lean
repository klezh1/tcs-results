module

public import SFM.PriorInvariant

/-!
# Committing to a batch of observations

At a public boundary the rule may choose a machine, a positive length,
and a continuation. Nothing else can interrupt the batch. The continuation
receives the observed word and the final posterior state of the machine,
including the true list of paid addresses. Virtual checks are actions of
the very same machine and consume a step even on failed branches.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Prior
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ α : Type} {S : List Q → Type}

/-- Change only the auxiliary public data. -/
def repack (s : State ι Q σ) (a : τ) : State ι Q τ :=
  ⟨a, s.paid, s.weight⟩

@[simp] theorem repack_data (s : State ι Q σ) : repack s s.data = s := rfl

@[simp] theorem repack_repack (s : State ι Q σ) (a : τ) (b : α) :
    repack (repack s a) b = repack s b := rfl

@[simp] theorem repack_positive [Fintype ι] (s : State ι Q σ) (a : τ) :
    (repack s a).positive ↔ s.positive := Iff.rfl

variable [Fintype B]

/-- The launch consumes one step. The remaining steps are compulsory. -/
structure Plan (ι Q R Y B σ τ : Type) [Fintype B] (S : List Q → Type) where
  remaining : ℕ
  pilot : Machine ι Q R Y B τ S
  localState : τ
  close : List (Letter R B) → State ι Q τ → σ

inductive Mode (ι Q R Y B σ τ : Type) [Fintype B] (S : List Q → Type)
  | ready (data : σ)
  | busy (plan : Plan ι Q R Y B σ τ S)

structure Macro (ι Q R Y B σ τ : Type) [Fintype ι] [Fintype B] (S : List Q → Type) where
  offer : ∀ s : State ι Q σ, s.positive → Plan ι Q R Y B σ τ S
  result : State ι Q σ → Y
  fallback : Y

variable (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)

namespace Plan
variable (p : Plan ι Q R Y B σ τ S)

def length : ℕ := p.remaining + 1

def first (s : State ι Q α) : Action ι Q B S s.paid :=
  p.pilot.act p.localState s.paid

def tail (e : Letter R B) : Plan ι Q R Y B σ τ S :=
  ⟨p.remaining - 1, p.pilot, p.pilot.update p.localState e,
    fun l a => p.close (e :: l) a⟩

def after (s : State ι Q α) (e : Letter R B) : State ι Q τ :=
  ⟨p.pilot.update p.localState e, (p.first s).paid,
    fun i => s.weight i * (p.first s).prob P x i e⟩

/-- A release at the end of a batch is automatic. It uses no extra call,
guard, draw or tick. -/
def next (s : State ι Q α) (e : Letter R B) : Mode ι Q R Y B σ τ S :=
  if p.remaining = 0 then .ready (p.close [e] (p.after P x s e))
  else .busy (p.tail e)

def decision (s : State ι Q (Mode ι Q R Y B σ τ S)) :
    Decision ι Q R B (Mode ι Q R Y B σ τ S) S s :=
  ⟨p.first s, p.next P x s⟩

theorem advance (s : State ι Q (Mode ι Q R Y B σ τ S)) (e : Letter R B) :
    (p.decision P x s).advance P x e =
      repack (p.after P x s e) (p.next P x s e) := rfl

/-- One public action, followed by an arbitrary continuation using its
reply and the updated state. The action is selected at the current list
of paid addresses. -/
def single (s : State ι Q σ) (a : Action ι Q B S s.paid) (u : τ) (y : Y)
    (f : List (Letter R B) → State ι Q τ → σ) : Plan ι Q R Y B σ τ S :=
  ⟨0, ⟨fun _ h => if e : s.paid = h then e ▸ a else .check (fun _ => false),
    fun t _ => t, fun _ => y⟩, u, f⟩

theorem single_first (s : State ι Q σ) (a : Action ι Q B S s.paid) (u : τ) (y : Y)
    (f : List (Letter R B) → State ι Q τ → σ) :
    (single s a u y f).first s = a := by simp [first, single]

/-- Absorbing public boundary used after termination. -/
def idle (s : State ι Q σ) (u : τ) (y : Y) : Plan ι Q R Y B σ τ S :=
  single s (.check (fun _ => true)) u y (fun _ _ => s.data)

end Plan

namespace Macro
variable [Fintype ι] (M : Macro ι Q R Y B σ τ S)

def current (s : State ι Q (Mode ι Q R Y B σ τ S)) (hs : s.positive) :
    Plan ι Q R Y B σ τ S :=
  match s.data with
  | .ready d => M.offer (repack s d) hs
  | .busy p => p

def rule : Rule ι Q R Y B (Mode ι Q R Y B σ τ S) S where
  decide s hs := (M.current s hs).decision P x s
  result s := match s.data with
    | .ready d => M.result (repack s d)
    | .busy _ => M.fallback

def start (s : State ι Q σ) : State ι Q (Mode ι Q R Y B σ τ S) :=
  repack s (.ready s.data)

theorem choose (s : State ι Q σ) (hs : s.positive) :
    M.current (start s) hs = M.offer s hs := rfl

theorem answer (s : State ι Q σ) :
    (M.rule P x).result (start s) = M.result s := rfl

theorem step (s : State ι Q (Mode ι Q R Y B σ τ S)) (hs : s.positive) :
    (M.rule P x).step s = (M.current s hs).decision P x s := by
  rw [Rule.step, dite_eq_left hs]
  rfl

theorem commit (s : State ι Q (Mode ι Q R Y B σ τ S)) (hs : s.positive)
    (e : Letter R B) :
    ((M.rule P x).step s).advance P x e =
      repack ((M.current s hs).after P x s e) ((M.current s hs).next P x s e) := by
  rw [M.step P x s hs]
  rfl

theorem idle (s : State ι Q σ) (hs : s.positive) (u : τ) (y : Y)
    (h : M.offer s hs = Plan.idle s u y) :
    (((M.rule P x).step (start s)).advance P x (.inr (.inl true))) =
      start s := by
  rw [M.commit P x _ hs, M.choose s hs, h]
  simp [Plan.idle, Plan.next, Plan.after, Plan.first, Plan.single, start,
    repack, Action.paid, Action.prob]

end Macro
end
end SFM.InformationCost
