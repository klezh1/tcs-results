module

public import SFM.FiniteMenuLocal
public import SFM.MeasuredSamplePayoff

/-!
# Deterministic subroutines inside a policy

Retain the paid history and its last public reply at the end of a
deterministic plan. An adaptive continuation may consume arbitrary
supported ratios on that enlarged history, then ask further queries.
No extra read is charged merely to retrieve the last reply.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels Transfer Simulation MeasuredSample PolicyTrace
open scoped Classical
noncomputable section

variable {Q Y Z : Type} {F : Finset (Form Q)} {h : List Q} {q d H : ℕ}

/-- Convert a deterministic plan to a policy without any signals. -/
def asPolicy (h : List Q) : {q : ℕ} → Plan Q (Menu.Signs ↥F) Y q → Tree (menu F) Y h q 0
  | _, .output y => .output y
  | _, .query r next => .query r fun v => asPolicy (r :: h) (next v)

/-- Supply the launch reply as well, in case the subroutine terminates
without ever making a query. The continuation is indexed by the exact
physical address history, including all earlier queries. -/
def thenPlan : {h : List Q} → Menu.Signs ↥F → {q : ℕ} → Plan Q (Menu.Signs ↥F) Y q →
    ((l : List Q) → Menu.Signs ↥F → Y → Tree (menu F) Z l d H) →
      Tree (menu F) Z h (d + q) H
  | h, v, q, .output y, k => widen (k h v y) (Nat.le_add_right d q) le_rfl
  | _, _, _, .query r next, k => .query r fun w => thenPlan w (next w) k

variable [Fintype Q]

theorem payoff_asPolicy (x : Q → ℝ) (g : Y → ℝ) (h : List Q)
    (t : Plan Q (Menu.Signs ↥F) Y q) :
    payoff (menu F) x g (asPolicy h t) = g (run (observe F) x h t) := by
  induction t generalizing h with
  | output => rfl
  | query r next ih => exact ih _ _

theorem payoff_thenPlan (x : Q → ℝ) (g : Z → ℝ) (h : List Q)
    (t : Plan Q (Menu.Signs ↥F) Y q)
    (k : (l : List Q) → Menu.Signs ↥F → Y → Tree (menu F) Z l d H) :
    payoff (menu F) x g (thenPlan (h := h) (observe F x h) t k) =
      let a := SignOracle.finish (observe F) x h t
      payoff (menu F) x g (k a.1 (observe F x a.1) a.2) := by
  induction t generalizing h with
  | output y =>
    rw [thenPlan, payoff_widen]
    rfl
  | query r next ih =>
    rw [thenPlan, payoff]
    exact ih _ _

/-- The complete transcript of a plan contains no signal bits. -/
def planLog (x : Q → ℝ) (h : List Q) : {q : ℕ} →
    Plan Q (Menu.Signs ↥F) Y q → Log (menu F)
  | _, .output _ => []
  | _, .query r next =>
    let a := observe F x (r :: h)
    .query r a :: planLog x (r :: h) (next a)

theorem planLog_addresses (x : Q → ℝ) (h : List Q) (t : Plan Q (Menu.Signs ↥F) Y q) :
    addresses h (planLog x h t) = (SignOracle.finish (observe F) x h t).1 := by
  induction t generalizing h with
  | output => rfl
  | query r next ih => exact ih _ _

theorem planLog_cost (x : Q → ℝ) (h : List Q) (t : Plan Q (Menu.Signs ↥F) Y q) :
    calls (planLog x h t) ≤ q ∧ signals (planLog x h t) = 0 := by
  induction t generalizing h with
  | output => simp [planLog, calls, signals]
  | query r next ih =>
    obtain ⟨hc, hs⟩ := ih (observe F x (r :: h)) (r :: h)
    simpa [planLog, calls, signals, List.countP_cons, Step.isQuery] using And.intro hc hs

theorem trial_asPolicy (legal : (Q → ℝ) → Prop) (valid : (Q → ℝ) → Y → Prop)
    (x : {x // legal x}) (h : List Q) (t : Plan Q (Menu.Signs ↥F) Y q)
    (g : Trace Q (Menu.Signs ↥F) Y (menu F).Label → ℝ) :
    (trial (experiment (menu F) legal valid) x (asPolicy h t)).mean g =
      g ⟨planLog x.val h t, run (observe F) x.val h t⟩ := by
  induction t generalizing h g with
  | output y => rw [asPolicy, mean_output]; rfl
  | query r next ih =>
    rw [asPolicy, mean_query, ih]
    rfl

/-- Even an output-dependent sign test is known on the actual transcript.
The answer and history of the deterministic subroutine are functions of
the observed replies only. -/
theorem planLog_determines {x y : Q → ℝ} {h : List Q} (t : Plan Q (Menu.Signs ↥F) Y q)
    (he : planLog x h t = planLog y h t) :
    SignOracle.finish (observe F) x h t = SignOracle.finish (observe F) y h t := by
  induction t generalizing h with
  | output => rfl
  | query r next ih =>
    rw [planLog, planLog] at he
    have h₁ : observe F x (r :: h) = observe F y (r :: h) :=
      (Step.query.inj (List.cons.inj he).1).2
    have h₂ := (List.cons.inj he).2
    rw [SignOracle.finish, SignOracle.finish, h₁]
    apply ih
    simpa only [h₁] using h₂

/-- Reconstruct the final vector of supported signs from the launch reply
and the intervening transcript. -/
theorem planLog_reply {x y : Q → ℝ} {h : List Q} (t : Plan Q (Menu.Signs ↥F) Y q)
    (h₀ : observe F x h = observe F y h) (he : planLog x h t = planLog y h t) :
    observe F x (SignOracle.finish (observe F) x h t).1 =
    observe F y (SignOracle.finish (observe F) y h t).1 := by
  induction t generalizing h with
  | output => exact h₀
  | query r next ih =>
    rw [planLog, planLog] at he
    have h₁ : observe F x (r :: h) = observe F y (r :: h) :=
      (Step.query.inj (List.cons.inj he).1).2
    have h₂ := (List.cons.inj he).2
    rw [SignOracle.finish, SignOracle.finish, h₁]
    apply ih _ h₁
    simpa only [h₁] using h₂

end
end SFM.FiniteMenu
