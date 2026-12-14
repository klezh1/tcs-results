module

public import SFM.Budget
public import SFM.Kernels

/-!
# A conditional theorem joining stopped accounting to finite transfer

A stopping record is a certificate for the **analysis**, never additional
information given to a query plan. Its fields state explicitly what has
to be checked for each prior. In particular, the existence of a policy
with these records is a hypothesis of the final theorem. Nothing here
constructs the prices, permutations or dynamic records for that policy.

The terminal accounting includes any overshoot of the last completed
batch. Physical policies already have a hard depth limit. We only count
outcomes known to be correct as successes in the comparison with the
implemented policy.
-/

@[expose] public section

namespace SFM.Certificate

open Finset SFM.Budget SFM.Kernels SFM.Transfer
open scoped Classical

noncomputable section

/-- The first terminal reason in the analytical run. -/
inductive Exit
  | correct
  | cap
  | identified
  | excluded
  | invalid
  | stalled
  deriving DecidableEq

structure Leaf where
  charge : ℕ
  reason : Exit

def flag (e : Exit) (l : Leaf) : ℝ := if l.reason = e then 1 else 0

/-- The assumptions do not include a bound on total failure or total
expected cost. These are consequences of the separate local estimates.
The only inequalities on failure probabilities here are those for the
three non-budget error sources. -/
structure Stopped (s : Scale) (d : ℕ) (success : ℝ) where
  size : ℕ
  law : Law Leaf (Fin size)
  accounts : Accounts s
  simulated : law.mean (flag .correct) ≤ success
  charged : law.mean (fun l => (l.charge : ℝ)) ≤ accounts.total
  atCap : ∀ i, 0 < law.weight i → (law.sample i).reason = .cap → d ≤ (law.sample i).charge
  onStall : ∀ i, 0 < law.weight i → (law.sample i).reason = .stalled →
    ∃ v : Charges, Stagnant s v
  ids : law.mean (flag .identified) ≤ s.p (-32)
  singleReturn : law.mean (flag .excluded) ≤ s.p (-31360000)
  virtual : law.mean (flag .invalid) ≤ 1 / 20

variable {s : Scale} {d H : ℕ} {success : ℝ}

theorem exhausted (r : Stopped s d success) (hd : s.p 63999968 ≤ d) :
    s.p 63999968 * r.law.mean (flag .cap) ≤ r.accounts.total := by
  apply le_trans _ r.charged
  unfold Law.mean
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (r.law.nonneg i).eq_or_lt with h | h
  · simp [← h]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ h.le
  by_cases hcap : (r.law.sample i).reason = .cap
  · simp only [flag, ite_eq_left hcap, mul_one]
    exact hd.trans (by exact_mod_cast r.atCap i h hcap)
  simp [flag, hcap]

theorem prior_bound (r : Stopped s d success) (hd : s.p 63999968 ≤ d) :
    4 / 5 ≤ success := by
  have hz : r.law.mean (flag .correct) + r.law.mean (flag .cap) +
      r.law.mean (flag .identified) + r.law.mean (flag .excluded) +
      r.law.mean (flag .invalid) = 1 := by
    unfold Law.mean
    simp only [← Finset.sum_add_distrib]
    refine Eq.trans ?_ r.law.total
    refine sum_congr rfl fun i _ => ?_
    rcases (r.law.nonneg i).eq_or_lt with h | h
    · simp [← h]
    have hn : (r.law.sample i).reason ≠ .stalled := by
      intro eq
      obtain ⟨v, hv⟩ := r.onStall i h eq
      exact no_stagnation hv
    cases he : (r.law.sample i).reason <;> simp_all only [flag, ite_true, ite_false,
      reduceCtorEq, mul_one, mul_zero, add_zero, zero_add, ne_eq, not_true_eq_false]
  apply prior_success r.accounts (exhausted r hd) r.virtual
  linarith [r.simulated, r.ids, r.singleReturn]

/-- The cap used in the paper, with upward rounding. -/
def depth (s : Scale) : ℕ := ⌈s.n ^ ((2 : ℝ) - 1 / 1000000)⌉₊

theorem depth_ge (s : Scale) : s.p 63999968 ≤ depth s := by
  rw [s.cap]
  exact Nat.le_ceil _

variable {Ω Code Q A R Y : Type} {S : List Q → Type}

/-- A separate stopped analysis is permitted for each prior. The action
menu, the depth and the number of binary signals must be common to all. -/
def HasAccounts (s : Scale) (P : Problem Ω Code Q A R Y S) (H : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (π : Law Ω ι),
    ∃ (m : ℕ) (μ : Law (Policy Q R Y S [] (depth s) H) (Fin m)),
      Nonempty (Stopped s (depth s)
        (μ.mean (fun t => π.mean (fun x => chance P P.prob x t))))

theorem bayes_of_accounts {P : Problem Ω Code Q A R Y S} (h : HasAccounts s P H) :
    Bayes P (depth s) H := by
  intro ι _ π
  obtain ⟨m, μ, ⟨r⟩⟩ := h ι π
  exact ⟨m, μ, prior_bound r (depth_ge s)⟩

/-- The conditional query bound for real submodular functions. The scale
must have the actual ground set size, and the finite prior policies and
their separate stopped estimates must be supplied. The output is a single
dyadic mixture of pure query plans valid on every real table. -/
theorem sfm_of_accounts {α I J : Type} [DecidableEq α] [Fintype α] [Finite I] [Finite J]
    (M : Menu (Finset α) I J) (hn : s.n = (Fintype.card α : ℝ))
    (h : HasAccounts s (M.exactProblem IsSubmodular) H) :
    ∃ (k b : ℕ) (L : List (Plan (Finset α) (Menu.Full I J (2 ^ k)) (Finset α)
        ⌈(Fintype.card α : ℝ) ^ ((2 : ℝ) - 1 / 1000000)⌉₊)),
      100 * (H + 1) < 2 ^ k ∧ L.length = 2 ^ b ∧
      ∀ x : {f : Finset α → ℝ // IsSubmodular f}, 3 * misses
        (fun t y => IsMinimizer y.val (run (M.paidReply (2 ^ k)) y.val [] t)) L x ≤ L.length := by
  have hb := bayes_of_accounts h
  unfold depth at hb
  rw [hn] at hb
  exact sfm_transfer M hb

end

end SFM.Certificate
