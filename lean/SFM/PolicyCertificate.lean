module

public import SFM.Certificate
public import SFM.PolicyTruncate
public import SFM.Information

/-!
# From extended execution paths to the physically capped policy

The monitor uses the exact execution distribution of an extended policy
of query depth D. Its threshold d is the physical query budget. A batch
can post its whole charge at its final observation. This lets the analysis
finish the batch crossing d and use its full observation law. All counters
are evaluated at the first failed virtual check, identification error,
charged cap or return.

The implemented policy is a truncation with depth d. The distribution
of its traces is obtained by cutting the extended ones before query d+1.
Every correct monitored leaf has strictly fewer than d calls by the local
billing hypothesis, hence survives this operation with its answer intact.

The hypotheses concern individual live returns, the local no-progress
alternative, separate cost categories and three distinct error events.
The comparison between the analysis and the implemented policy is a
conclusion. No bound on total success is a field of the monitor.
-/

@[expose] public section

namespace SFM.PolicyCertificate

open Finset Kernels Budget Certificate PolicyTrace
open scoped Classical

noncomputable section

variable {Ω Code Q A R Y : Type} {S : List Q → Type} {κ ι : Type}

/-- Cumulative query charges and auxiliary counts. Rejections count the
epochs that discarded this world, not every version of an exclusion flag. -/
structure Counters where
  tests : ℕ
  births : ℕ
  inserted : ℕ
  repairs : ℕ
  epochs : ℕ
  rejected : ℕ

def Counters.total (c : Counters) : ℕ := c.tests + c.births + c.inserted + c.repairs

/-- Independent choices are recorded as finite labels at the prefix
where they become available. The record need not identify the full policy
lottery index or any unused part of its seed. -/
structure Record (Q R : Type) (S : List Q → Type) where
  observed : List (Step Q R S)
  disclosed : List ℕ

/-- Public information at a prefix consists of the physical observations
and the selected discrete disclosures. Both kinds of virtual checks use
the actual input and this record. Cumulative rejection counts can depend
on the input, while the query charge that triggers the cap is public. -/
structure Monitor (κ Ω Q R : Type) (S : List Q → Type) where
  disclose : κ → List (Step Q R S) → List ℕ
  verify : Ω → Record Q R S → Prop
  identificationError : Ω → Record Q R S → Prop
  bill : Ω → Record Q R S → Counters
  charge_known : ∀ x y c, (bill x c).total = (bill y c).total
  excludedAtReturn : Ω → Record Q R S → Prop
  stallReport : Record Q R S → Option Charges

namespace Monitor

variable (M : Monitor κ Ω Q R S) (d : ℕ) (w : Outcome κ Ω Q R Y S)

def record (k : ℕ) : Record Q R S :=
  ⟨w.path.log.take k, M.disclose w.choice (w.path.log.take k)⟩

def checked (k : ℕ) : Prop := M.verify w.input (M.record w k)

def badID (k : ℕ) : Prop := M.identificationError w.input (M.record w k)

def atTime (k : ℕ) : Counters := M.bill w.input (M.record w k)

def outside : Prop := M.excludedAtReturn w.input (M.record w w.path.log.length)

def stalled := M.stallReport (M.record w w.path.log.length)

theorem cap_public {z : Outcome κ Ω Q R Y S} {t : ℕ}
    (he : M.record w t = M.record z t) : (M.atTime w t).total = (M.atTime z t).total := by
  rw [atTime, atTime, he, M.charge_known w.input z.input]

/-- At a live prefix all virtual checks passed and the charged cap has
not yet been reached. The empty prefix is checked as well. -/
def live (k : ℕ) : Prop := M.checked w k ∧ ¬M.badID w k ∧ (M.atTime w k).total < d

theorem terminates : ∃ k, k = w.path.log.length ∨ ¬M.live d w k :=
  ⟨_, Or.inl rfl⟩

/-- The chronological first stop. The extended answer is not inspected
to select a stopping prefix. -/
def first : ℕ := Nat.find (M.terminates d w)

theorem first_le : M.first d w ≤ w.path.log.length :=
  Nat.find_min' (M.terminates d w) (Or.inl rfl)

theorem before_first {k : ℕ} (hk : k < M.first d w) : M.live d w k := by
  by_contra hn
  exact Nat.find_min (M.terminates d w) hk (Or.inr hn)

theorem stops : M.first d w = w.path.log.length ∨ ¬M.live d w (M.first d w) :=
  Nat.find_spec (M.terminates d w)

/-- All checks through the extended answer passed and every allowance
stayed strictly below the cap. -/
def completed : Prop := ∀ k, k ≤ w.path.log.length → M.live d w k

theorem completed_iff :
    M.completed d w ↔ M.live d w (M.first d w) := by
  constructor
  · exact fun h => h _ (M.first_le d w)
  · intro hl k hk
    have hlen := (M.stops d w).resolve_right (not_not.mpr hl)
    rcases (hk.trans hlen.ge).eq_or_lt with h | h
    · exact h.symm ▸ hl
    · exact M.before_first d w h

theorem completed_full (hc : M.completed d w) : M.first d w = w.path.log.length :=
  (M.stops d w).resolve_right (not_not.mpr ((M.completed_iff d w).mp hc))

def book : Counters := M.atTime w (M.first d w)

/-- Tie convention at a stopped prefix. A failed check takes priority
over a simultaneous cap. The physical algorithm never receives this flag. -/
def reason : Exit :=
  if ¬M.checked w (M.first d w) then .invalid
  else if M.badID w (M.first d w) then .identified
  else if d ≤ (M.book d w).total then .cap
  else if M.outside w then .excluded
  else if M.stalled w = none then .correct else .stalled

/-- Charge at least the actual calls through the analytical prefix.
There is no demand to pay for calls strictly after a failed check. -/
def leaf : Leaf :=
  ⟨max (calls (w.path.log.take (M.first d w))) (M.book d w).total, M.reason d w⟩

theorem cap (h : (M.leaf d w).reason = .cap) : d ≤ (M.leaf d w).charge := by
  have hb : d ≤ (M.book d w).total := by
    by_contra hlt
    simp only [leaf, reason, ite_eq_right hlt] at h
    split_ifs at h
  exact hb.trans (le_max_right _ _)

theorem invalid_iff : (M.leaf d w).reason = .invalid ↔ ¬M.checked w (M.first d w) := by
  simp only [leaf, reason]
  split_ifs <;> simp_all

def lostIdentification : Prop := M.checked w (M.first d w) ∧ M.badID w (M.first d w)

def lostReturn : Prop :=
  M.completed d w ∧ M.outside w

theorem identified (h : (M.leaf d w).reason = .identified) : M.lostIdentification d w := by
  simp only [lostIdentification]
  simp only [leaf, reason] at h
  grind

theorem excluded (h : (M.leaf d w).reason = .excluded) : M.lostReturn d w := by
  simp only [lostReturn, completed_iff, live]
  simp only [leaf, reason, book] at h
  grind

/-- Every prefix passed the guards on a clean return or a local stall. -/
def clean : Prop :=
  M.completed d w ∧ ¬M.outside w

theorem correct (h : (M.leaf d w).reason = .correct) :
    M.clean d w ∧ M.stalled w = none := by
  simp only [clean, completed_iff, live]
  simp only [leaf, reason, book] at h
  grind

theorem stall (h : (M.leaf d w).reason = .stalled) :
    M.clean d w ∧ ∃ v, M.stalled w = some v := by
  simp only [clean, completed_iff, live]
  simp only [leaf, reason, book] at h
  rw [← Option.ne_none_iff_exists']
  grind

end Monitor

/-- Once a virtual failure or charged cap has occurred, changing the
unexamined extended suffix cannot change the stopping time or leaf.
In particular the final physical result need not match the analysis
on these prefixes. -/
theorem Monitor.stop_stable (M : Monitor κ Ω Q R S) (d : ℕ)
    {w z : Outcome κ Ω Q R Y S} (hx : z.input = w.input)
    (hsame : ∀ k, k ≤ M.first d w → M.record z k = M.record w k)
    (hstop : ¬M.live d w (M.first d w)) :
    M.first d z = M.first d w ∧ M.leaf d z = M.leaf d w := by
  have hlog : z.path.log.take (M.first d w) = w.path.log.take (M.first d w) :=
    congrArg Record.observed (hsame _ le_rfl)
  have hlen : M.first d w ≤ z.path.log.length := by
    have hl := congrArg List.length hlog
    rw [List.length_take_of_le (M.first_le d w), List.length_take] at hl
    omega
  have hlive (k : ℕ) (hk : k ≤ M.first d w) : M.live d z k ↔ M.live d w k := by
    simp only [Monitor.live, Monitor.checked, Monitor.badID, Monitor.atTime, hx, hsame k hk]
  have hf : M.first d z = M.first d w := by
    apply le_antisymm
    · exact Nat.find_min' (M.terminates d z)
        (Or.inr (mt (hlive _ le_rfl).mp hstop))
    · by_contra! hg
      have hp := (hlive _ hg.le).mpr (M.before_first d w hg)
      exact (ne_of_lt (hg.trans_le hlen)) ((M.stops d z).resolve_right (not_not.mpr hp))
  have hc : M.checked z (M.first d z) ↔ M.checked w (M.first d w) := by
    simp only [Monitor.checked, hf, hx, hsame _ le_rfl]
  have hi : M.badID z (M.first d z) ↔ M.badID w (M.first d w) := by
    simp only [Monitor.badID, hf, hx, hsame _ le_rfl]
  have hb : M.book d z = M.book d w := by
    simp only [Monitor.book, Monitor.atTime, hf, hx, hsame _ le_rfl]
  have hr : M.reason d z = M.reason d w := by
    by_cases h : M.checked w (M.first d w)
    · by_cases hbad : M.badID w (M.first d w)
      · simp [Monitor.reason, hc, h, hi, hbad]
      · have hd : d ≤ (M.book d w).total := le_of_not_gt (fun hn => hstop ⟨h, hbad, hn⟩)
        simp [Monitor.reason, hc, h, hi, hbad, hb, hd]
    · simp [Monitor.reason, hc, h]
  exact ⟨hf, by simp only [Monitor.leaf, hf, hlog, hb, hr]⟩

/-! ## Attaching counters and local obligations to the execution law -/

variable {s : Scale} {D H : ℕ} [Fintype ι] [Fintype κ]
variable (P : Problem Ω Code Q A R Y S) (π : Law Ω ι)
variable (μ : Law (Policy Q R Y S [] D H) κ) (M : Monitor κ Ω Q R S) (d : ℕ)

/-- Only executions of positive joint probability have pathwise duties.
Conditions refer to the extended continuation and its actual answer.
The comparison with the physical policy is proved below. -/
structure Pathwise (s : Scale) : Prop where
  paid : ∀ w, Occurs P π μ w →
    calls (w.path.log.take (M.first d w)) ≤ (M.book d w).total
  answer : ∀ w, Occurs P π μ w → M.clean d w → M.stalled w = none → valid P w
  progress : ∀ w, Occurs P π μ w → M.clean d w →
    ∀ v, M.stalled w = some v → Stagnant s v

/-- Expected value of a named cumulative counter at the analytical stop. -/
def count (f : Counters → ℕ) : ℝ :=
  (joint P π μ).mean (fun w => (f (M.book d w) : ℝ))

theorem count_nonneg (f : Counters → ℕ) : 0 ≤ count P π μ M d f :=
  sum_nonneg (fun i _ => mul_nonneg ((joint P π μ).nonneg i) (Nat.cast_nonneg _))

/-- An event on the joint law of actual executions. -/
def probability (E : Outcome κ Ω Q R Y S → Prop) : ℝ :=
  (joint P π μ).mean (fun w => if E w then 1 else 0)


/-! ## The adapted history on exactly the same executions -/

/-- Finite probability space for the entropy and stopping-time modules. -/
def pathLaw : Resample.Law (Index κ ι H) :=
  ⟨(joint P π μ).weight, (joint P π μ).nonneg, (joint P π μ).total⟩

/-- Each snapshot shows the extended prefix and the independent choices
disclosed there. At the analytical stop it also records the stop time and
virtual outcomes. Neither the latent retention flag, future observations,
unused tape padding nor the policy index is added to the snapshot. -/
abbrev View (Q R : Type) (S : List Q → Type) :=
  Record Q R S × Option (ℕ × Bool × Bool)

def view (d : ℕ) (w : Outcome κ Ω Q R Y S) (t : ℕ) : View Q R S :=
  (M.record w (min t (M.first d w)),
    if M.first d w ≤ t then
      some (M.first d w, decide (M.checked w (M.first d w)), decide (M.lostIdentification d w))
    else none)

omit [Fintype κ] in
/-- Distinct seeds producing the same public record are indistinguishable
in this snapshot before the analysis stops. -/
theorem live_view (d t : ℕ) (w z : Outcome κ Ω Q R Y S)
    (hw : t < M.first d w) (hz : t < M.first d z) (he : M.record w t = M.record z t) :
    view M d w t = view M d z t := by
  simp only [view, min_eq_left hw.le, min_eq_left hz.le, ite_eq_right hw.not_ge,
    ite_eq_right hz.not_ge, he]

/-- Reveal successive snapshots, retaining all earlier observations. -/
def history : Ticks.History (Index κ ι H) (ℕ → Option (View Q R S)) where
  μ := pathLaw P π μ
  info := fun t i k => if k ≤ t then some (view M d ((joint P π μ).sample i) k) else none
  refines := by
    intro t i j he
    funext k
    by_cases hk : k ≤ t
    · simpa only [ite_eq_left hk, ite_eq_left (hk.trans (Nat.le_succ t))] using congrFun he k
    · simp only [ite_eq_right hk]

/-- Analytical stopping is a genuine stopping time of the revealed history. -/
def stop : Information.Stop (history P π μ M d) where
  time := fun i => M.first d ((joint P π μ).sample i)
  known := by
    intro t i j he ht
    have hh := congrFun he t
    simp only [history, le_refl, ite_true, Option.some.injEq] at hh
    have hv := congrArg (fun v => v.2) hh
    simp only [view, ite_eq_left ht] at hv
    split at hv
    · exact (Prod.mk.inj (Option.some.inj hv)).1
    · contradiction

/-- The entire pre-stop filtration depends only on the sequence of
public records, even when the private choices of policy differ. -/
theorem live_history {i j : Index κ ι H} {t : ℕ}
    (hi : t < (stop P π μ M d).time i) (hj : t < (stop P π μ M d).time j)
    (he : ∀ k, k ≤ t → M.record ((joint P π μ).sample i) k =
      M.record ((joint P π μ).sample j) k) :
    (history P π μ M d).info t i = (history P π μ M d).info t j := by
  funext k
  by_cases hk : k ≤ t
  · have hv := live_view M d k ((joint P π μ).sample i) ((joint P π μ).sample j)
      (hk.trans_lt hi) (hk.trans_lt hj) (he k hk)
    simp only [history, ite_eq_left hk, hv]
  · simp only [history, ite_eq_right hk]

/-- Log length counts the extended queries and actual signal outcomes. -/
theorem log_length (l : List (Step Q R S)) : l.length = calls l + signals l := by
  induction l with
  | nil => simp [calls, signals]
  | cons e l ih =>
    unfold calls signals at *
    rw [List.length_cons, List.countP_cons, List.countP_cons]
    cases e.isQuery <;> simp <;> omega

theorem stop_bound (i : Index κ ι H) : (stop P π μ M d).time i ≤ D + H := by
  refine (M.first_le d _).trans ?_
  rw [log_length]
  obtain ⟨hd, hH⟩ := joint_caps P π μ i
  exact Nat.add_le_add hd hH

/-- Average over fibers of the actual stopped transcript. This is used
only once for the conditional return, without a union bound on its time. -/
theorem from_posterior (E : Outcome κ Ω Q R Y S → Prop) {r : ℝ}
    (h : ∀ i, 0 < (joint P π μ).weight i →
      Resample.posterior (pathLaw P π μ) (stop P π μ M d).view
        (fun j => if E ((joint P π μ).sample j) then 1 else 0) i ≤ r) :
    probability P π μ E ≤ r := by
  let f := fun j => if E ((joint P π μ).sample j) then (1 : ℝ) else 0
  change Movement.avg (pathLaw P π μ) f ≤ r
  unfold Movement.avg
  rw [← Resample.mean_posterior (pathLaw P π μ) (stop P π μ M d).view f]
  exact (Movement.avg_mono (pathLaw P π μ) (g := fun _ => r) h).trans_eq
    (Movement.avg_const _ r)

/-- The virtual error occurs at precisely its first failed prefix. -/
def firstFailure (d k : ℕ) (w : Outcome κ Ω Q R Y S) : Prop :=
  M.first d w = k ∧ ¬M.checked w k

theorem virtual_sum :
    probability P π μ (fun w => ¬M.checked w (M.first d w)) =
      ∑ k ∈ range (D + H + 1), probability P π μ (firstFailure M d k) := by
  unfold probability Law.mean
  rw [sum_comm (s := range (D + H + 1))]
  apply sum_congr rfl
  intro i _
  let w := (joint P π μ).sample i
  have hk : M.first d w ∈ range (D + H + 1) := mem_range.mpr
    (Nat.lt_succ_of_le (stop_bound P π μ M d i))
  rw [sum_eq_single_of_mem (M.first d w) hk]
  · simp [firstFailure, w]
  · intro k _ hn
    have he : M.first d ((joint P π μ).sample i) ≠ k := Ne.symm hn
    simp [firstFailure, he]

/-- Component estimates for the analytical stopping rule. In particular
there is no free-standing expected total charge or success scalar. -/
structure Estimates (s : Scale) : Prop where
  starts : count P π μ M d Counters.epochs ≤
    s.p 1 * (s.p 32000024 + s.p 31360000 * count P π μ M d Counters.rejected)
  filter : count P π μ M d Counters.rejected ≤
    s.p 1 * s.p (-31488000) * count P π μ M d Counters.epochs
  tests : count P π μ M d Counters.tests ≤
    s.p 1 * s.p 31999936 * (s.p 32000000 + s.p 31360000 * count P π μ M d Counters.rejected)
  births : count P π μ M d Counters.births ≤
    s.p 1 * s.p 31999936 * count P π μ M d Counters.epochs
  inserted : count P π μ M d Counters.inserted ≤ s.p 1 * s.p 63776000
  repairs : count P π μ M d Counters.repairs ≤ s.p 1 * s.p 34624000 * s.p 24277718
  ids : probability P π μ (M.lostIdentification d) ≤ s.p (-32)
  excluded : ∀ i, 0 < (joint P π μ).weight i →
    Resample.posterior (pathLaw P π μ) (stop P π μ M d).view
      (fun j => if M.lostReturn d ((joint P π μ).sample j) then 1 else 0) i ≤ s.p (-31360000)
  virtual : ∃ risk : ℕ → ℝ,
    (∀ k ∈ range (D + H + 1), probability P π μ (firstFailure M d k) ≤ risk k) ∧
      ∑ k ∈ range (D + H + 1), risk k ≤ 1 / 20

def accounts (he : Estimates P π μ M d s) : Accounts s where
  epochs := count P π μ M d Counters.epochs
  rejected := count P π μ M d Counters.rejected
  cycle := ⟨he.starts, he.filter, count_nonneg P π μ M d _, count_nonneg P π μ M d _⟩
  tests := count P π μ M d Counters.tests
  births := count P π μ M d Counters.births
  inserted := count P π μ M d Counters.inserted
  repairs := count P π μ M d Counters.repairs
  tests_le := he.tests
  births_le := he.births
  inserted_le := he.inserted
  repairs_le := he.repairs

theorem accounts_total (he : Estimates P π μ M d s) :
    (accounts P π μ M d he).total = count P π μ M d Counters.total := by
  simp only [Accounts.total, accounts, count, Counters.total, Law.mean,
    Nat.cast_add, mul_add, sum_add_distrib]

/-! ## The stopped law is a projection, never an independent input -/

/-- Reindex the extended executions by a finite ordinal as required by
`Certificate.Stopped`. This changes neither paths nor weights. -/
def row (i : Fin (Fintype.card (Index κ ι H))) : Index κ ι H :=
  (Fintype.equivFin (Index κ ι H)).symm i

def leaves : Law Leaf (Fin (Fintype.card (Index κ ι H))) where
  sample := fun i => M.leaf d ((joint P π μ).sample (row i))
  weight := fun i => (joint P π μ).weight (row i)
  nonneg := fun i => (joint P π μ).nonneg (row i)
  total := by
    exact (Fintype.sum_equiv (Fintype.equivFin (Index κ ι H)).symm _
      (joint P π μ).weight (fun _ => rfl)).trans (joint P π μ).total

theorem leaves_mean (f : Leaf → ℝ) :
    (leaves P π μ M d).mean f = (joint P π μ).mean (fun w => f (M.leaf d w)) := by
  unfold Law.mean
  exact Fintype.sum_equiv (Fintype.equivFin (Index κ ι H)).symm _ _ (fun _ => rfl)

theorem mean_le {f g : Outcome κ Ω Q R Y S → ℝ}
    (h : ∀ w, Occurs P π μ w → f w ≤ g w) :
    (joint P π μ).mean f ≤ (joint P π μ).mean g := by
  refine sum_le_sum (fun i _ => ?_)
  rcases ((joint P π μ).nonneg i).eq_or_lt with hi | hi
  · rw [← hi, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h _ (occurs_of_positive P π μ i hi)) hi.le

theorem flag_le (e : Exit) (E : Outcome κ Ω Q R Y S → Prop)
    (h : ∀ w, Occurs P π μ w → (M.leaf d w).reason = e → E w) :
    (leaves P π μ M d).mean (flag e) ≤ probability P π μ E := by
  rw [leaves_mean]
  apply mean_le
  intro w hw
  by_cases he : (M.leaf d w).reason = e
  · simp [flag, he, h w hw he]
  · simp only [flag, ite_eq_right he]
    split <;> simp

/-- On a completed path the analytical stop is at the answer. The bill at
this one prefix pays for every query on the path. No bound on intermediate
prefixes of a batch is needed. -/
theorem completed_calls_lt (hp : Pathwise P π μ M d s) (w : Outcome κ Ω Q R Y S)
    (hw : Occurs P π μ w) (hc : M.completed d w) : calls w.path.log < d := by
  have h := hp.paid w hw
  rw [M.completed_full d w hc, List.take_length] at h
  exact h.trans_lt ((M.completed_iff d w).mp hc).2.2

/-- Every credited answer survives the physical cut with its entire
trace unchanged. -/
theorem correct_survives (y : Y) (hp : Pathwise P π μ M d s) (w : Outcome κ Ω Q R Y S)
    (hw : Occurs P π μ w) (h : (M.leaf d w).reason = .correct) :
    cutOutcome y d w = w ∧ valid P w := by
  obtain ⟨hc, hs⟩ := M.correct d w h
  exact ⟨cutOutcome_eq y d w (completed_calls_lt P π μ M d hp w hw hc.1).le,
    hp.answer w hw hc hs⟩

/-- Compare the extended ledger to the actual capped policy using the
trace pushforward. Invalid, capped and other failed paths can return
any value. -/
theorem simulated (y : Y) (hp : Pathwise P π μ M d s) :
    (leaves P π μ M d).mean (flag .correct) ≤
      (truncateLaw μ y d).mean (fun t => π.mean (fun x => chance P P.prob x t)) := by
  rw [← joint_reward, joint_truncate]
  apply flag_le P π μ M d .correct (fun w => valid P (cutOutcome y d w))
  intro w hw h
  obtain ⟨hcut, hv⟩ := correct_survives P π μ M d y hp w hw h
  rwa [hcut]

/-- All four components of the charged total are expectations at the
same stop, including any final overshoot. -/
theorem charged (hp : Pathwise P π μ M d s) (he : Estimates P π μ M d s) :
    (leaves P π μ M d).mean (fun l => (l.charge : ℝ)) ≤ (accounts P π μ M d he).total := by
  rw [accounts_total, leaves_mean]
  apply mean_le
  intro w hw
  exact (Nat.cast_le (α := ℝ)).mpr (max_le (hp.paid w hw) le_rfl)

/-- The analysis uses the extended execution law for all counters.
Its success guarantee concerns the physically capped policy. -/
def stopped (y : Y) (hp : Pathwise P π μ M d s) (he : Estimates P π μ M d s) :
    Stopped s d ((truncateLaw μ y d).mean (fun t => π.mean (fun x => chance P P.prob x t))) where
  size := Fintype.card (Index κ ι H)
  law := leaves P π μ M d
  accounts := accounts P π μ M d he
  simulated := simulated P π μ M d y hp
  charged := charged P π μ M d hp he
  atCap := fun i _ h => M.cap d ((joint P π μ).sample (row i)) h
  onStall := by
    intro i hi hs
    have hw := occurs_of_positive P π μ (row i) hi
    obtain ⟨hc, v, hv⟩ := M.stall d ((joint P π μ).sample (row i)) hs
    exact ⟨v, hp.progress _ hw hc v hv⟩
  ids := (flag_le P π μ M d .identified (M.lostIdentification d)
    (fun w _ => M.identified d w)).trans he.ids
  singleReturn := (flag_le P π μ M d .excluded (M.lostReturn d)
    (fun w _ => M.excluded d w)).trans (from_posterior P π μ M d _ he.excluded)
  virtual := (flag_le P π μ M d .invalid (fun w => ¬M.checked w (M.first d w))
    (fun w _ => (M.invalid_iff d w).mp)).trans (by
      obtain ⟨risk, h, hsum⟩ := he.virtual
      rw [virtual_sum]
      exact (sum_le_sum h).trans hsum)

/-- Per-prior proof with the exact input and policy types used by Bayes. -/
theorem prior_bound (y : Y) (hp : Pathwise P π μ M d s) (he : Estimates P π μ M d s)
    (hd : s.p 63999968 ≤ d) :
    4 / 5 ≤ (truncateLaw μ y d).mean (fun t => π.mean (fun x => chance P P.prob x t)) :=
  Certificate.prior_bound (stopped P π μ M d y hp he) hd

/-! ## Integration with Bayes and the exact SFM theorem -/

/-- The physical query and signal budgets and both menus are fixed
before quantifying over the prior. The analysis may use any finite
extended depth D for its last batch, and a fallback answer y. -/
def HasTraces (s : Scale) (P : Problem Ω Code Q A R Y S) (H : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (π : Law Ω ι),
    ∃ (m D : ℕ) (_y : Y) (μ : Law (Policy Q R Y S [] D H) (Fin m))
      (M : Monitor (Fin m) Ω Q R S),
      Pathwise P π μ M (depth s) s ∧ Estimates P π μ M (depth s) s

theorem accounts_of_traces {P : Problem Ω Code Q A R Y S} (h : HasTraces s P H) :
    HasAccounts s P H := by
  intro ι _ π
  obtain ⟨m, D, y, μ, M, hp, he⟩ := h ι π
  exact ⟨m, truncateLaw μ y (depth s), ⟨stopped P π μ M (depth s) y hp he⟩⟩

theorem bayes_of_traces {P : Problem Ω Code Q A R Y S} (h : HasTraces s P H) :
    Bayes P (depth s) H :=
  bayes_of_accounts (accounts_of_traces h)

/-- Conditional on the pathwise and component estimates, a single dyadic
mixture works for every real submodular table. The monitoring data are
used only in the proof. The output plans see only paid comparisons. -/
theorem sfm_of_traces {α I J : Type} [DecidableEq α] [Fintype α] [Finite I] [Finite J]
    (menu : Menu (Finset α) I J) (hn : s.n = (Fintype.card α : ℝ))
    (h : HasTraces s (menu.exactProblem IsSubmodular) H) :
    ∃ (k b : ℕ) (L : List (Transfer.Plan (Finset α) (Menu.Full I J (2 ^ k)) (Finset α)
        ⌈(Fintype.card α : ℝ) ^ ((2 : ℝ) - 1 / 1000000)⌉₊)),
      100 * (H + 1) < 2 ^ k ∧ L.length = 2 ^ b ∧
      ∀ x : {f : Finset α → ℝ // IsSubmodular f}, 3 * Transfer.misses
        (fun t y => IsMinimizer y.val (Transfer.run (menu.paidReply (2 ^ k)) y.val [] t)) L x ≤
          L.length :=
  sfm_of_accounts menu hn (accounts_of_traces h)

end

end SFM.PolicyCertificate
