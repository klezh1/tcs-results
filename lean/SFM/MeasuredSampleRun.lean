module

public import SFM.MeasuredSampleBind
public import SFM.PriorRule

/-!
# Executing a paid subroutine inside a finite-prior rule

One public frame stores the current policy, chronological log and paid
addresses. Each ordinary query or signal consumes a step. After an early
answer only deterministic successful checks occur, so a caller may choose
a fixed end time without revealing unused bits. The host can proceed with
arbitrary decisions at that end time.

The state and transition functions below use no hidden input. The separate
row likelihood update is that of the original prior rule.
-/

@[expose] public section
namespace SFM.MeasuredSample.Run

open Finset Kernels PolicyTrace Prior
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y Z ι B σ : Type} {S : List Q → Type}
    {h : List Q} {q b : ℕ}

/-- A public state. The current policy carries the exact history at
which its signal labels are supported. -/
structure Frame (Q R Z : Type) (S : List Q → Type) where
  paid : List Q
  queries : ℕ
  coins : ℕ
  policy : Policy Q R Z S paid queries coins
  log : List (Step Q R S)

/-- Remove unused allowances from a terminal frame. -/
def done (h : List Q) (z : Trace Q R Z S) : Frame Q R Z S :=
  ⟨h, 0, 0, .output z.answer, z.log⟩

def frame (l : List (Step Q R S)) :
    {h : List Q} → {q b : ℕ} → Policy Q R Z S h q b → Frame Q R Z S
  | h, _, _, .output z => done h ⟨l, z⟩
  | h, _, _, .query a next => ⟨h, _, _, .query a next, l⟩
  | h, _, _, .signal s next => ⟨h, _, _, .signal s next, l⟩

/-- Upper bound on the remaining physical steps. -/
def steps (p : Policy Q R Z S h q b) : ℕ :=
  (frame [] p).queries + (frame [] p).coins

theorem steps_le (p : Policy Q R Z S h q b) : steps p ≤ q + b := by
  cases p <;> simp [steps, frame, done]

/-- A legal observation determines the new public frame. Values on
letters outside the current action's alphabet have zero likelihood. -/
def next (l : List (Step Q R S)) :
    {h : List Q} → {q b : ℕ} → Policy Q R Z S h q b → Letter R B → Frame Q R Z S
  | _, _, _, .query a k, .inl r => frame (l ++ [.query a r]) (k r)
  | h, _, _, .signal s k, .inr (.inl u) => frame (l ++ [.signal h s u]) (k u)
  | _, _, _, p, _ => frame l p

/-- Only replies and bit values need to be encoded. Query addresses and
signal labels are determined by the public launch state and earlier letters. -/
def letter : Step Q R S → Letter R B
  | .query _ r => .inl r
  | .signal _ _ u => .inr (.inl u)

/-- Since a known policy determines when the answer is reached, padding
does not create a new branch. -/
def word (t : ℕ) (l : List (Step Q R S)) : List (Letter R B) :=
  l.map letter ++ List.replicate (t - l.length) (.inr (.inl true))

theorem word_cons (t : ℕ) (e : Step Q R S) (l : List (Step Q R S)) :
    word (B := B) (t+1) (e :: l) = letter e :: word t l := by
  simp [word]

theorem word_length {t : ℕ} {l : List (Step Q R S)} (hl : l.length ≤ t) :
    (word (B := B) t l).length = t := by
  simp only [word, List.length_append, List.length_map, List.length_replicate]
  omega

variable [Fintype ι] [Fintype B]

def action : {h : List Q} → {q b : ℕ} → Policy Q R Z S h q b → Action ι Q B S h
  | _, _, _, .output _ => .check (fun _ => true)
  | _, _, _, .query a _ => .ask a
  | _, _, _, .signal s _ => .signal s

/-- The host can store additional state around a running block. Time
zero is reserved for the continuation. -/
def launch (put : ℕ → Frame Q R Z S → σ) (t : ℕ) (l : List (Step Q R S))
    (p : Policy Q R Z S h q b) (w : ι → ℝ) : State ι Q σ :=
  ⟨put t (frame l p), h, w⟩

/-- A local transition condition. It constrains only positive states
with a nonzero number of steps remaining. -/
def Executes (F : Rule ι Q R Y B σ S) (put : ℕ → Frame Q R Z S → σ) : Prop :=
  ∀ {h : List Q} {q b : ℕ} (t : ℕ) (l : List (Step Q R S)) (p : Policy Q R Z S h q b)
    (w : ι → ℝ) (hs : (launch put (t+1) l p w).positive),
    F.decide (launch put (t+1) l p w) hs =
      ⟨action p, fun e => put t (next l p e)⟩

theorem Executes.step {F : Rule ι Q R Y B σ S} {put : ℕ → Frame Q R Z S → σ}
    (hf : Executes F put) (t : ℕ) (l : List (Step Q R S)) (p : Policy Q R Z S h q b)
    (w : ι → ℝ) (hs : (launch put (t+1) l p w).positive) :
    F.step (launch put (t+1) l p w) = ⟨action p, fun e => put t (next l p e)⟩ := by
  rw [Rule.step, dite_eq_left hs]
  exact hf t l p w hs

/-- A standalone host. Other hosts may retain unrelated public data. -/
def rule (answer : Frame Q R Z S → Y) :
    Rule ι Q R Y B (ℕ × Frame Q R Z S) S where
  decide s _ :=
    let z := s.data.2
    if he : z.paid = s.paid then
      ⟨he ▸ action z.policy, fun e => (s.data.1 - 1, next z.log z.policy e)⟩
    else ⟨.check (fun _ => true), fun _ => s.data⟩
  result s := answer s.data.2

theorem rule_executes (answer : Frame Q R Z S → Y) :
    Executes (rule (ι := ι) (B := B) answer) Prod.mk := by
  intro h q b t l p w hs
  cases p <;> simp [rule, launch, frame, done, action, next]

end
end SFM.MeasuredSample.Run
