module

public import SFM.PriorContinuation

/-!
# A prior strategy chosen from local rules

The state kept by the rule is augmented with the exact list of paid
addresses and the current unnormalized likelihood of each row. It is
enough to supply the next action at a reached state. The machine handles
zero-mass nodes itself. The choice of an action requires no information
about later actions, later guards, or the law of eventual success.
-/

@[expose] public section
namespace SFM.Prior
open Finset Kernels
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ : Type} {S : List Q → Type}
    [Fintype B] {T t : ℕ}

structure State (ι Q σ : Type) where
  data : σ
  paid : List Q
  weight : ι → ℝ

namespace State
variable [Fintype ι] (s : State ι Q σ)

def mass := ∑ i, s.weight i

def positive : Prop := (∀ i, 0 ≤ s.weight i) ∧ 0 < s.mass

def rows (hs : s.positive) : Resample.Law ι where
  p i := s.weight i / s.mass
  nonneg i := div_nonneg (hs.1 i) hs.2.le
  total := by rw [← sum_div]; exact div_self hs.2.ne'

theorem support (hs : s.positive) (i : ι) :
    0 < (s.rows hs).p i ↔ 0 < s.weight i := div_pos_iff_of_pos_right hs.2

def initial (π : Law Ω ι) (z : σ) : State ι Q σ := ⟨z, [], π.weight⟩

theorem initial_positive (π : Law Ω ι) (z : σ) :
    (initial (Q := Q) π z).positive :=
  ⟨π.nonneg, (show 0 < ∑ i, π.weight i by rw [π.total]; norm_num)⟩

end State

/-- A decision uses just the public state. Its outcome determines the
new auxiliary data, while the address and likelihood updates are fixed. -/
structure Decision (ι Q R B σ : Type) [Fintype B] (S : List Q → Type)
    (s : State ι Q σ) where
  action : Action ι Q B S s.paid
  next : Letter R B → σ

variable (P : Problem Ω Code Q A R Y S) (x : ι → Ω)

def Decision.advance {s : State ι Q σ} (a : Decision ι Q R B σ S s)
    (e : Letter R B) : State ι Q σ :=
  ⟨a.next e, a.action.paid, fun i => s.weight i * a.action.prob P x i e⟩

/-- The fallback at a null node is public and need not produce a
posterior. The action taken there is a deterministic check. -/
structure Rule (ι Q R Y B σ : Type) [Fintype ι] [Fintype B] (S : List Q → Type) where
  decide : ∀ s : State ι Q σ, s.positive → Decision ι Q R B σ S s
  result : State ι Q σ → Y

namespace Rule
variable [Fintype ι] (F : Rule ι Q R Y B σ S)

def step (s : State ι Q σ) : Decision ι Q R B σ S s :=
  if h : s.positive then F.decide s h else ⟨.check (fun _ => true), fun _ => s.data⟩

def machine : Machine ι Q R Y B (State ι Q σ) S where
  act s h := if e : s.paid = h then e ▸ (F.step s).action else .check (fun _ => false)
  update s := (F.step s).advance P x
  answer := F.result

theorem machine_act (s : State ι Q σ) :
    (F.machine P x).act s s.paid = (F.step s).action := by simp [machine]

theorem finish_cons (s : State ι Q σ) (e : Letter R B) (l : List (Letter R B)) :
    let u := (F.step s).advance P x e
    (F.machine P x).finish s s.paid (e :: l) =
      (F.machine P x).finish u u.paid l := by
  rw [Machine.finish, machine_act]
  rfl

theorem finish_state (s : State ι Q σ) (l : List (Letter R B)) :
    let u := (F.machine P x).finish s s.paid l
    u.1.paid = u.2 ∧
      ∀ i, u.1.weight i = s.weight i * (F.machine P x).likelihood P x s s.paid i l := by
  induction l generalizing s with
  | nil => simp [Machine.finish, Machine.likelihood]
  | cons e l ih =>
    dsimp only
    rw [finish_cons]
    have hh := ih ((F.step s).advance P x e)
    refine ⟨hh.1,fun i => ?_⟩
    rw [hh.2 i, Machine.likelihood, machine_act, ← mul_assoc]
    rfl

variable (π : Law Ω ι) (z : σ)

/-- Public snapshot from the recorded prefix. -/
def read (l : List (Letter R B)) :=
  ((F.machine P π.sample).finish (State.initial π z) [] l).1

theorem read_weight (l : List (Letter R B)) (i : ι) :
    (F.read P π z l).weight i =
      (F.machine P π.sample).weights P π (State.initial π z) l i :=
  (F.finish_state P π.sample (State.initial π z) l).2 i

theorem read_snoc (l : List (Letter R B)) (e : Letter R B) :
    F.read P π z (l ++ [e]) = (F.step (F.read P π z l)).advance P π.sample e := by
  unfold read
  rw [Machine.finish_append]
  rfl

variable [Fintype R]

theorem read_positive (a : Point ι R B T) (ht : t ≤ T)
    (ha : 0 < ((F.machine P π.sample).law P π (State.initial π z) T).p a) :
    (F.read P π z ((List.ofFn a.2).take t)).positive := by
  constructor
  · intro i
    rw [read_weight]
    exact Machine.weights_nonneg _ _ _ _ _ _
  · simp only [State.mass, read_weight]
    exact Machine.positive _ _ _ _ a ht ha

theorem read_posterior (a : Point ι R B T) (ht : t ≤ T)
    (ha : 0 < ((F.machine P π.sample).law P π (State.initial π z) T).p a)
    (f : ι → ℝ) :
    let M := F.machine P π.sample
    let u := State.initial (Q := Q) π z
    Resample.posterior (M.law P π u T) ((M.history P π u T).info t)
      (fun w => f w.1) a =
      Movement.avg ((F.read P π z ((List.ofFn a.2).take t)).rows
        (F.read_positive P π z a ht ha)) f := by
  dsimp only
  rw [Machine.posterior _ _ _ _ a ht]
  simp only [Movement.avg, State.rows, State.mass, read_weight, div_mul_eq_mul_div, ← sum_div]

end Rule
end
end SFM.Prior
