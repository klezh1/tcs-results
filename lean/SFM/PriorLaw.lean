module

public import SFM.PriorCompile
public import SFM.Information

/-!
# Execution law of a finite-prior machine

The underlying points are prior indices and actual observation words.
The law includes check failures, all independent disclosures and the last
complete batch. The only credit given to a point in the success comparison
is for a valid answer reached without a failed check or a query overrun.
-/

@[expose] public section
namespace SFM.Prior
open Finset Kernels
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ : Type} {S : List Q → Type}
  [Fintype B] {T : ℕ}

abbrev Word (R B : Type) (T : ℕ) := Fin T → Letter R B
abbrev Point (ι R B : Type) (T : ℕ) := ι × Word R B T

theorem sum_words [Fintype R] (f : List (Letter R B) → ℝ) :
    (∑ u : Word R B (T+1), f (List.ofFn u)) =
      ∑ e : Letter R B, ∑ t : Word R B T, f (e :: List.ofFn t) := by
  let q : Letter R B × Word R B T ≃ Word R B (T+1) := Fin.consEquiv (fun _ => Letter R B)
  rw [← Fintype.sum_prod_type' (fun e t => f (e :: List.ofFn t))]
  refine (Fintype.sum_equiv q _ _ ?_).symm
  rintro ⟨e,t⟩
  change _ = f (List.ofFn (Fin.cons e t))
  rw [List.ofFn_succ]
  simp

namespace Machine

variable (P : Problem Ω Code Q A R Y S) (x : ι → Ω)
  (M : Machine ι Q R Y B σ S)

/-- Public state and paid addresses after reading this word. -/
def finish (z : σ) (h : List Q) : List (Letter R B) → σ × List Q
  | [] => (z,h)
  | e :: l => finish (M.update z e) (M.act z h).paid l

def calls (z : σ) (h : List Q) : List (Letter R B) → ℕ
  | [] => 0
  | e :: l => (M.act z h).calls + calls (M.update z e) (M.act z h).paid l

def passes (z : σ) (h : List Q) : List (Letter R B) → Prop
  | [] => True
  | e :: l => (M.act z h).keep e ∧ passes (M.update z e) (M.act z h).paid l

def likelihood (z : σ) (h : List Q) (i : ι) : List (Letter R B) → ℝ
  | [] => 1
  | e :: l => (M.act z h).prob P x i e *
      likelihood (M.update z e) (M.act z h).paid i l

theorem likelihood_nonneg (z : σ) (h : List Q) (i : ι) (l : List (Letter R B)) :
    0 ≤ M.likelihood P x z h i l := by
  induction l generalizing z h with
  | nil => exact zero_le_one
  | cons e l ih => exact mul_nonneg ((M.act z h).nonneg P x i e) (ih _ _)

theorem calls_paid (z : σ) (h : List Q) (l : List (Letter R B)) :
    (M.finish z h l).2.length = h.length + M.calls z h l := by
  induction l generalizing z h with
  | nil => rfl
  | cons e l ih => rw [finish, ih, Action.length_paid, calls, add_assoc]

theorem likelihood_append (z : σ) (h : List Q) (i : ι) (l r : List (Letter R B)) :
    M.likelihood P x z h i (l ++ r) = M.likelihood P x z h i l *
      M.likelihood P x (M.finish z h l).1 (M.finish z h l).2 i r := by
  induction l generalizing z h with
  | nil => simp [likelihood, finish]
  | cons e l ih =>
    rw [List.cons_append, likelihood, ih, likelihood, finish, mul_assoc]

theorem finish_append (z : σ) (h : List Q) (l r : List (Letter R B)) :
    M.finish z h (l ++ r) = M.finish (M.finish z h l).1 (M.finish z h l).2 r := by
  induction l generalizing z h with
  | nil => rfl
  | cons e l ih => exact ih _ _

/-- The credit event does not condition on the budget when computing
the law of the next observation. -/
def good (z : σ) (h : List Q) (d : ℕ) (i : ι) (l : List (Letter R B)) : Prop :=
  M.passes z h l ∧ M.calls z h l ≤ d ∧
    P.valid (P.tag (x i)) (M.answer (M.finish z h l).1)

theorem good_cons (z : σ) (h : List Q) (d : ℕ) (i : ι)
    (e : Letter R B) (l : List (Letter R B)) :
    M.good P x z h d i (e :: l) ↔
      ((M.act z h).calls ≤ d ∧ (M.act z h).keep e) ∧
      M.good P x (M.update z e) (M.act z h).paid (d - (M.act z h).calls) i l := by
  simp only [good, passes, calls, finish]
  constructor
  · rintro ⟨⟨he,ht⟩,hc,hv⟩
    exact ⟨⟨by omega,he⟩,ht,by omega,hv⟩
  · rintro ⟨⟨ha,he⟩,ht,hc,hv⟩
    exact ⟨⟨he,ht⟩,by omega,hv⟩

variable [Fintype R]

theorem likelihood_total (z : σ) (h : List Q) (i : ι) (T : ℕ) :
    ∑ u : Word R B T, M.likelihood P x z h i (List.ofFn u) = 1 := by
  induction T generalizing z h with
  | zero => simp [Word, likelihood]
  | succ T ih =>
    rw [sum_words (M.likelihood P x z h i)]
    simp only [likelihood, ← mul_sum, ih, mul_one, Action.total]

theorem value_eq_sum (z : σ) (h : List Q) (d : ℕ) (T : ℕ) (i : ι) :
    M.value P x z h d T i =
      ∑ u : Word R B T, M.likelihood P x z h i (List.ofFn u) *
        (if M.good P x z h d i (List.ofFn u) then 1 else 0) := by
  induction T generalizing z h d with
  | zero => simp [Word, value, good, likelihood, calls, passes, finish, reward]
  | succ T ih =>
    rw [sum_words (fun l => M.likelihood P x z h i l *
      (if M.good P x z h d i l then 1 else 0)), value]
    unfold Action.actual
    apply sum_congr rfl
    intro e _
    simp only [ih, mul_sum]
    apply sum_congr rfl
    intro l _
    rw [likelihood, good_cons]
    unfold Action.credit
    split <;> rename_i hs <;> simp [hs]

variable [Fintype ι] (π : Law Ω ι) (z : σ) (T : ℕ)

def law : Resample.Law (Point ι R B T) where
  p w := π.weight w.1 * M.likelihood P π.sample z [] w.1 (List.ofFn w.2)
  nonneg w := mul_nonneg (π.nonneg _) (M.likelihood_nonneg P _ _ _ _ _)
  total := by
    simp only [Point, Fintype.sum_prod_type, ← mul_sum, likelihood_total, mul_one, π.total]

def history : Ticks.History (Point ι R B T) (List (Letter R B)) where
  μ := M.law P π z T
  info t w := (List.ofFn w.2).take t
  refines := by
    intro t a b he
    simpa only [List.take_take, min_eq_left (Nat.le_succ _)] using
      congrArg (List.take t) he

def succeeds (d : ℕ) (w : Point ι R B T) :=
  M.good P π.sample z [] d w.1 (List.ofFn w.2)

theorem success_eq (d : ℕ) :
    Movement.prob (M.law P π z T).p (M.succeeds P π z T d) =
      ∑ i, π.weight i * M.value P π.sample z [] d T i := by
  simp only [Movement.prob, Movement.flag, Point, Fintype.sum_prod_type, law,
    succeeds, value_eq_sum, mul_sum, mul_assoc]
  rfl

theorem compile_law (d : ℕ) (h : 4 / 5 ≤
    Movement.prob (M.law P π z T).p (M.succeeds P π z T d)) :
    ∃ (n : ℕ) (μ : Law (Policy Q R Y S [] d T) (Fin n)),
      4 / 5 ≤ μ.mean (fun p => π.mean (fun y => chance P P.prob y p)) := by
  rw [M.success_eq P π z T d] at h
  exact M.one_policy P π z T d h

end Machine
end
end SFM.Prior
