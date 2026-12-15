module

public import SFM.RestrictionAuditGround
public import SFM.PriorRisk
public import SFM.Budget

/-!
# Permanent identifications under the current posterior

The choice of the pair depends only on the public posterior. Its equality
test is virtual. On a passing row the surviving representatives still
describe the designated minimizer, and the posterior cost of a failure is
the pre-check distance of the chosen pair.
-/

@[expose] public section
namespace SFM.RestrictionAudit

open Finset Movement Prior Kernels
open scoped Classical
noncomputable section

variable {n : ℕ} {ι Q R B σ Ω A Y Code : Type} {S : List Q → Type}

def bits (X : ι → Finset (Fin n)) (j : Index n) (a : ι) := bit (X a) j

section
variable [Fintype ι] (μ : Resample.Law ι) (X : ι → Finset (Fin n))

def distance (i j : Index n) := prob μ.p fun a => bits X i a ≠ bits X j a

theorem distance_eq (i j : Index n) :
    distance μ X i j = gap (fun _ => True) (bits X i) (bits X j) μ.p := by
  simp only [distance, gap_eq, true_and]

theorem distance_symm (i j : Index n) : distance μ X i j = distance μ X j i := by
  unfold distance
  exact congrArg (prob μ.p) (funext fun _ => propext ne_comm)

theorem distance_fixed {b c : Bool} (h : b ≠ c) :
    distance μ X (.inl b) (.inl c) = 1 := by
  simpa [distance, bits, bit, prob, flag, h] using μ.total

theorem Ground.ordinary (g : Ground n) (s : Budget.Scale) :
    g.Separated (distance μ X) (s.p (-32000032)) ∨
      ∃ m : Ground.Move g, distance μ X (g.origin m.first) (g.origin m.second) <
        s.p (-32000032) := by
  refine g.separate_or_move _ _ (distance_symm μ X) ?_
  intro b c h
  rw [distance_fixed μ X h, ← s.pzero]
  exact s.mono (by decide)

end

namespace Ground

/-- Feasibility on positive rows, with no requirement on discarded rows. -/
def Valid (g : Ground n) (w : ι → ℝ) (X : ι → Finset (Fin n)) : Prop :=
  ∀ a, 0 < w a → Retains g.labels (X a)

theorem start_valid (w : ι → ℝ) (X : ι → Finset (Fin n)) :
    (start n).Valid w X := fun a _ => retains_original (X a)

variable {g : Ground n} {w : ι → ℝ} {X : ι → Finset (Fin n)}

theorem Valid.restrict (h : g.Valid w X) {u : ι → ℝ} (hu : ∀ i, 0 < u i → 0 < w i) :
    g.Valid u X := fun i hi => h i (hu i hi)

theorem Valid.solved {f : ι → Finset (Fin n) → ℝ}
    (h : g.Valid w (fun a => designated (f a))) (hg : g.size = 0) :
    ∀ a, 0 < w a → IsMinimizer (f a) (expand g.labels ∅) :=
  fun a ha => g.fixed hg (h a ha)

section
variable [Fintype B] (P : Problem Ω Code Q A R Y S) (x : ι → Ω)
  {u : State ι Q σ}

theorem Valid.advance (h : g.Valid u.weight X) (d : Decision ι Q R B σ S u) (e : Letter R B) :
    g.Valid (d.advance P x e).weight X := by
  refine h.restrict (fun a ha => ?_)
  exact pos_of_mul_pos_left ha (d.action.nonneg P x a e)

end

namespace Move

variable [Fintype B] (m : Move g) (X : ι → Finset (Fin n))
  (u : State ι Q σ) (onPass : Ground n → σ) (onFail : σ)

/-- On failure the caller supplies its absorbing state. -/
def decision : Decision ι Q R B σ S u where
  action := .check fun i => decide (m.agrees (X i))
  next
    | .inr (.inl true) => onPass m.next
    | _ => onFail

variable (P : Problem Ω Code Q A R Y S) (x : ι → Ω)

local notation "D" => (m.decision (R := R) (B := B) (S := S) X u onPass onFail)

theorem free : (D).action.calls = 0 ∧ (D).action.coins = 0 ∧ (D).action.paid = u.paid :=
  ⟨rfl, rfl, rfl⟩

theorem pass_weight (i : ι) :
    ((D).advance P x (.inr (.inl true))).weight i =
      if m.agrees (X i) then u.weight i else 0 := by
  by_cases h : m.agrees (X i) <;> simp [Decision.advance, decision, Action.prob, h]

theorem pass_support (i : ι) :
    0 < ((D).advance P x (.inr (.inl true))).weight i ↔ 0 < u.weight i ∧ m.agrees (X i) := by
  rw [pass_weight]
  by_cases h : m.agrees (X i) <;> simp [h]

theorem pass_valid (h : g.Valid u.weight X) :
    m.next.Valid ((D).advance P x (.inr (.inl true))).weight X := by
  intro i hi
  obtain ⟨hw,ha⟩ := (m.pass_support (B := B) X u onPass onFail P x i).mp hi
  exact m.keep (h i hw) ha

variable [Fintype ι]

theorem risk (hu : u.positive) :
    prob (u.rows hu).p (D).action.fault =
      distance (u.rows hu) X (g.origin m.first) (g.origin m.second) := by
  unfold distance
  refine congrArg (prob (u.rows hu).p) (funext fun i => ?_)
  change (decide (m.agrees (X i)) = false) = (¬ m.agrees (X i))
  by_cases hi : m.agrees (X i) <;> simp [hi]

theorem passed (π : Kernels.Law Ω ι) (e : Letter R B) (hu : u.positive)
    (hk : (D).action.keep e) (hp : ((D).advance P π.sample e).positive) :
    e = .inr (.inl true) := by
  obtain ⟨_,i,_,hi⟩ := (D).parent P π e hu.1 hp
  rcases e with r | b | a
  · simp [decision, Action.prob] at hi
  · cases b
    · simp [decision, Action.keep] at hk
    · rfl
  · simp [decision, Action.prob] at hi

theorem success (π : Kernels.Law Ω ι) (e : Letter R B) (hu : u.positive)
    (hk : (D).action.keep e) (hp : ((D).advance P π.sample e).positive) (h : g.Valid u.weight X) :
    ((D).advance P π.sample e).data = onPass m.next ∧
    m.next.size + 1 = g.size ∧ m.next.Valid ((D).advance P π.sample e).weight X := by
  rw [m.passed X u onPass onFail P π e hu hk hp]
  exact ⟨rfl, m.next_size, m.pass_valid X u onPass onFail P π.sample h⟩

end Move
end Ground

end
end SFM.RestrictionAudit
