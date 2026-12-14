module

public import SFM.Kernels

/-!
# The exact execution law of a finite policy

A trace contains actual queries and their original replies, requested
signal labels and returned bits, and the physical output. No random
threshold or hidden validity bit appears in the trace. Each execution is
indexed by a bounded bit string. Unused suffixes must be all false to
have positive mass, so padding never duplicates a positive path.

The joint law uses the independent prior and policy lottery of
`SFM.Kernels.Bayes`. Its terminal reward is proved equal to the original
recursive success probability before any rounding.
-/

@[expose] public section

namespace SFM.PolicyTrace

open Finset Kernels
open scoped Classical

noncomputable section

variable {Ω Code Q A R Y : Type} {S : List Q → Type}

/-- Observations are chronological. The history attached to a signal is
the list of paid addresses, most recent first, as required by the policy. -/
inductive Step (Q R : Type) (S : List Q → Type)
  | query (q : Q) (reply : R)
  | signal (h : List Q) (s : S h) (bit : Bool)

/-- A complete physical trace, including the actual answer. -/
structure Trace (Q R Y : Type) (S : List Q → Type) where
  log : List (Step Q R S)
  answer : Y

def Trace.prepend (e : Step Q R S) (z : Trace Q R Y S) : Trace Q R Y S :=
  ⟨e :: z.log, z.answer⟩

def Step.isQuery : Step Q R S → Bool
  | .query _ _ => true
  | .signal _ _ _ => false

def calls (l : List (Step Q R S)) : ℕ := l.countP Step.isQuery

def signals (l : List (Step Q R S)) : ℕ := l.countP (fun e => !e.isQuery)

variable (P : Problem Ω Code Q A R Y S)

/-- Only the original reply is sent to the continuation. -/
def reply (x : Ω) (h : List Q) := P.read h (P.obs (P.tag x) h)

/-- The local execution relation does not test analytical events.
Even a branch with probability zero must obey the physical caps. -/
inductive Follows (P : Problem Ω Code Q A R Y S) (x : Ω) :
    {h : List Q} → {d H : ℕ} → Policy Q R Y S h d H → Trace Q R Y S → Prop
  | output {h d H} (y : Y) : Follows P x (h := h) (d := d) (H := H) (.output y) ⟨[], y⟩
  | query {h d H} (q : Q) (next : R → Policy Q R Y S (q :: h) d H) {z : Trace Q R Y S}
      (tail : Follows P x (next (reply P x (q :: h))) z) :
      Follows P x (.query q next) (z.prepend (.query q (reply P x (q :: h))))
  | signal {h d H} (s : S h) (next : Bool → Policy Q R Y S h d H) (b : Bool)
      {z : Trace Q R Y S} (tail : Follows P x (next b) z) :
      Follows P x (.signal s next) (z.prepend (.signal h s b))

variable {h : List Q} {d H : ℕ} {x : Ω} {p : Policy Q R Y S h d H}

theorem Follows.caps {P : Problem Ω Code Q A R Y S} {z : Trace Q R Y S}
    (hz : Follows P x p z) : calls z.log ≤ d ∧ signals z.log ≤ H := by
  induction hz with
  | output y => simp [calls, signals]
  | query q next tail ih =>
    simp only [Trace.prepend, calls, signals, List.countP_cons, Step.isQuery] at *
    simp [ih.1, ih.2]
  | signal s next b tail ih =>
    simp only [Trace.prepend, calls, signals, List.countP_cons, Step.isQuery] at *
    simp [ih.1, ih.2]

/-- This is an enumeration index for the genuine biased outcomes, not an
independent uniform tape. Unused coordinates have only one admissible value. -/
abbrev Bits (H : ℕ) := Fin H → Bool

def execute (x : Ω) :
    {h : List Q} → {d H : ℕ} → Policy Q R Y S h d H → Bits H → Trace Q R Y S
  | _, _, _, .output y, _ => ⟨[], y⟩
  | l, _, _, .query q next, u =>
    (execute x (next (reply P x (q :: l))) u).prepend (.query q (reply P x (q :: l)))
  | l, _, _, .signal s next, u =>
    (execute x (next (u 0)) (Fin.tail u)).prepend (.signal l s (u 0))

theorem follows (x : Ω) (p : Policy Q R Y S h d H) (u : Bits H) :
    Follows P x p (execute P x p u) := by
  induction p with
  | output y => exact .output y
  | query q next ih => exact .query q next (ih _ _)
  | signal s next ih => exact .signal s next (u 0) (ih _ _)

/-- Actual probability of the specified branch of one binary signal. -/
def branch (p : ℝ) (b : Bool) := if b then p else 1 - p

/-- A query itself is deterministic. -/
def factor (x : Ω) : Step Q R S → ℝ
  | .query _ _ => 1
  | .signal l s b => branch (P.prob x l s) b

def weight (x : Ω) :
    {h : List Q} → {d H : ℕ} → Policy Q R Y S h d H → Bits H → ℝ
  | _, _, _, .output _, u => if u = (fun _ => false) then 1 else 0
  | l, _, _, .query q next, u => weight x (next (reply P x (q :: l))) u
  | l, _, _, .signal s next, u =>
    branch (P.prob x l s) (u 0) * weight x (next (u 0)) (Fin.tail u)

theorem weight_nonneg (x : Ω) (p : Policy Q R Y S h d H) (u : Bits H) :
    0 ≤ weight P x p u := by
  induction p with
  | output y => rw [weight]; split <;> simp
  | query q next ih => exact ih _ _
  | @signal l d H s next ih =>
    rw [weight]
    refine mul_nonneg ?_ (ih _ _)
    unfold branch
    split
    · exact (P.bounds x l s).1
    · exact sub_nonneg.mpr (P.bounds x l s).2

/-- The unnormalized path product has exactly one factor per actual
transition. A deterministic query has factor one. -/
def product (x : Ω) (z : Trace Q R Y S) := (z.log.map (factor P x)).prod

theorem Follows.index {P : Problem Ω Code Q A R Y S} {z : Trace Q R Y S}
    (hz : Follows P x p z) :
    ∃ u : Bits H, execute P x p u = z ∧ weight P x p u = product P x z := by
  induction hz with
  | output y => exact ⟨fun _ => false, rfl, by simp [weight, product]⟩
  | query q next tail ih =>
    obtain ⟨u, hu, hw⟩ := ih
    exact ⟨u, by rw [execute, hu], by simp [weight, product, Trace.prepend, factor, hw]⟩
  | signal s next b tail ih =>
    obtain ⟨u, hu, hw⟩ := ih
    refine ⟨Fin.cons b u, ?_, ?_⟩
    · simp only [execute, Fin.cons_zero, Fin.tail_cons, hu]
    · simp only [weight, Fin.cons_zero, Fin.tail_cons, hw, product, Trace.prepend,
        List.map_cons, List.prod_cons, factor]

theorem weight_product (p : Policy Q R Y S h d H) (u : Bits H)
    (hu : 0 < weight P x p u) : weight P x p u = product P x (execute P x p u) := by
  induction p with
  | output y =>
    rw [weight] at hu ⊢
    split
    · rfl
    · next hn => simp [hn] at hu
  | query q next ih =>
    rw [weight, execute]
    simp only [product, Trace.prepend, List.map_cons, List.prod_cons, factor, one_mul]
    exact ih _ u hu
  | signal s next ih =>
    rw [weight] at hu ⊢
    have ht := (weight_nonneg P x (next (u 0)) (Fin.tail u)).lt_of_ne
      (fun he => by rw [← he, mul_zero] at hu; exact lt_irrefl _ hu)
    rw [execute, ih _ _ ht]
    simp only [product, Trace.prepend, List.map_cons, List.prod_cons, factor]

private theorem padding {y : Y} {u : Bits H}
    (hu : 0 < weight P x (h := h) (d := d) (.output y) u) : u = fun _ => false := by
  by_contra he
  simp [weight, he] at hu

theorem positive_unique (p : Policy Q R Y S h d H) (u v : Bits H)
    (hu : 0 < weight P x p u) (hv : 0 < weight P x p v)
    (he : (execute P x p u).log = (execute P x p v).log) : u = v := by
  induction p with
  | output y => exact (padding P hu).trans (padding P hv).symm
  | query q next ih =>
    exact ih _ u v hu hv (List.cons.inj he).2
  | signal s next ih =>
    rw [weight] at hu hv
    simp only [execute, Trace.prepend, List.cons.injEq, Step.signal.injEq] at he
    have hb : u 0 = v 0 := by simpa using he.1
    rw [hb] at hu
    have ht := (weight_nonneg P x (next (v 0)) (Fin.tail u)).lt_of_ne
      (fun he => by rw [← he, mul_zero] at hu; exact lt_irrefl _ hu)
    have ht' := (weight_nonneg P x (next (v 0)) (Fin.tail v)).lt_of_ne
      (fun he => by rw [← he, mul_zero] at hv; exact lt_irrefl _ hv)
    have hh := he.2
    rw [hb] at hh
    have htail := ih _ _ _ ht ht' hh
    exact (Fin.cons_self_tail u).symm.trans (by rw [hb, htail, Fin.cons_self_tail])

/-- Exact mass of every feasible trace, even when the product is zero. -/
theorem trace_mass {z : Trace Q R Y S} (hz : Follows P x p z) :
    ∑ u : Bits H, (if execute P x p u = z then weight P x p u else 0) = product P x z := by
  obtain ⟨v, hv, hv'⟩ := hz.index
  rw [sum_eq_single v]
  · rw [ite_eq_left hv, hv']
  · intro u _ hne
    by_cases h : execute P x p u = z
    · rw [ite_eq_left h]
      rcases (weight_nonneg P x p u).eq_or_lt with hw | hw
      · exact hw.symm
      have ht := weight_product P p u hw
      rw [h, ← hv'] at ht
      exact False.elim (hne (positive_unique P p u v hw (ht ▸ hw)
        (congrArg Trace.log (h.trans hv.symm))))
    · exact ite_eq_right h
  · simp

/-! ## One input and one fixed policy -/

private theorem sum_cons (f : Bits (H + 1) → ℝ) :
    ∑ u, f u = ∑ b : Bool, ∑ v : Bits H, f (Fin.cons b v) := by
  let e : Bool × Bits H ≃ Bits (H + 1) := Fin.consEquiv (fun _ => Bool)
  rw [← Fintype.sum_equiv e (fun z => f (Fin.cons z.1 z.2)) f (fun _ => rfl),
    Fintype.sum_prod_type]

theorem weight_total (x : Ω) (p : Policy Q R Y S h d H) :
    ∑ u, weight P x p u = 1 := by
  induction p with
  | output y => simp [weight]
  | query q next ih =>
    simp only [weight]
    exact ih _
  | signal s next ih =>
    rw [sum_cons, Fintype.sum_bool]
    simp only [weight, Fin.cons_zero, Fin.tail_cons, ← mul_sum, ih, branch, ite_true,
      Bool.false_eq_true, ite_false, mul_one]
    ring

/-- Exact trace distribution on one real input. -/
def trial (x : Ω) (p : Policy Q R Y S h d H) : Law (Trace Q R Y S) (Bits H) where
  sample := execute P x p
  weight := weight P x p
  nonneg := weight_nonneg P x p
  total := weight_total P x p

theorem mean_output (x : Ω) (y : Y) (f : Trace Q R Y S → ℝ) :
    (trial P x (h := h) (d := d) (H := H) (.output y)).mean f = f ⟨[], y⟩ := by
  simp [trial, Law.mean, weight, execute]

theorem mean_query (x : Ω) (q : Q) (next : R → Policy Q R Y S (q :: h) d H)
    (f : Trace Q R Y S → ℝ) :
    (trial P x (.query q next)).mean f =
      (trial P x (next (reply P x (q :: h)))).mean
        (fun z => f (z.prepend (.query q (reply P x (q :: h))))) := by
  simp only [trial, Law.mean, execute, weight]

theorem mean_signal (x : Ω) (s : S h) (next : Bool → Policy Q R Y S h d H)
    (f : Trace Q R Y S → ℝ) :
    (trial P x (.signal s next)).mean f =
      mix (P.prob x h s) (fun b =>
        (trial P x (next b)).mean (fun z => f (z.prepend (.signal h s b)))) := by
  unfold Law.mean
  rw [sum_cons, Fintype.sum_bool]
  simp only [trial, execute, weight, Fin.cons_zero, Fin.tail_cons, branch, ite_true,
    Bool.false_eq_true, ite_false, mix, mul_sum, mul_assoc]

/-- Terminal reward in the actual execution law agrees with the recursive
success probability using the original, unrounded kernels. -/
theorem terminal_reward (x : Ω) (p : Policy Q R Y S h d H) :
    (trial P x p).mean (fun z => reward P (P.tag x) z.answer) =
      chance P P.prob x p := by
  induction p with
  | output y => rw [mean_output, chance]
  | query q next ih =>
    rw [mean_query, chance]
    exact ih _
  | signal s next ih =>
    rw [mean_signal, chance]
    exact congrArg (mix _) (funext ih)

/-! ## The finite prior and independent policy lottery -/

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Result available to the analysis. The policy index identifies the
independent choice. Repetitions of the same prior input and unused bits
are not retained. The policy itself has access only to its own replies. -/
structure Outcome (κ Ω Q R Y : Type) (S : List Q → Type) where
  choice : κ
  input : Ω
  path : Trace Q R Y S

abbrev Index (κ ι : Type) (H : ℕ) := κ × ι × Bits H

variable (π : Law Ω ι) (μ : Law (Policy Q R Y S [] d H) κ)

/-- First choose a policy and input independently, then use the true
transition law belonging to that input and policy. -/
def joint : Law (Outcome κ Ω Q R Y S) (Index κ ι H) where
  sample := fun ⟨k, i, u⟩ =>
    ⟨k, π.sample i, execute P (π.sample i) (μ.sample k) u⟩
  weight := fun ⟨k, i, u⟩ =>
    μ.weight k * (π.weight i * weight P (π.sample i) (μ.sample k) u)
  nonneg := fun ⟨k, i, u⟩ =>
    mul_nonneg (μ.nonneg k) (mul_nonneg (π.nonneg i) (weight_nonneg P _ _ u))
  total := by
    simp only [Index, Fintype.sum_prod_type, ← mul_sum, weight_total, mul_one, π.total, μ.total]

theorem joint_mean (f : Outcome κ Ω Q R Y S → ℝ) :
    (joint P π μ).mean f =
      ∑ k, μ.weight k * π.mean (fun x => (trial P x (μ.sample k)).mean
        (fun z => f ⟨k, x, z⟩)) := by
  simp only [Law.mean, joint, trial, Index, Fintype.sum_prod_type, mul_assoc, mul_sum]

/-- Whether the physical answer is valid on the actual sampled input. -/
def valid (w : Outcome κ Ω Q R Y S) : Prop := P.valid (P.tag w.input) w.path.answer

/-- The success quantity in Bayes is an expectation over physical paths. -/
theorem joint_reward :
    (joint P π μ).mean (fun w => if valid P w then 1 else 0) =
      μ.mean (fun t => π.mean (fun x => chance P P.prob x t)) := by
  change (joint P π μ).mean (fun w => reward P (P.tag w.input) w.path.answer) = _
  rw [joint_mean]
  simp only [terminal_reward]
  rfl

/-- Positive executions characterized without the auxiliary bit string. -/
structure Occurs (w : Outcome κ Ω Q R Y S) : Prop where
  choice : 0 < μ.weight w.choice
  input : ∃ i, 0 < π.weight i ∧ π.sample i = w.input
  follows : Follows P w.input (μ.sample w.choice) w.path
  positive : 0 < product P w.input w.path

theorem occurs_of_positive (i : Index κ ι H) (hi : 0 < (joint P π μ).weight i) :
    Occurs P π μ ((joint P π μ).sample i) := by
  obtain ⟨k, j, u⟩ := i
  change 0 < μ.weight k * (π.weight j * weight P (π.sample j) (μ.sample k) u) at hi
  have hk := (μ.nonneg k).lt_of_ne (fun he => by simp [← he] at hi)
  have hj := (π.nonneg j).lt_of_ne (fun he => by simp [← he] at hi)
  have hu := (weight_nonneg P (π.sample j) (μ.sample k) u).lt_of_ne
    (fun he => by simp [← he] at hi)
  exact ⟨hk, ⟨j, hj, rfl⟩, follows P _ _ _, (weight_product P _ _ hu) ▸ hu⟩

theorem occurs_iff (w : Outcome κ Ω Q R Y S) :
    Occurs P π μ w ↔ ∃ i, 0 < (joint P π μ).weight i ∧ (joint P π μ).sample i = w := by
  constructor
  · rintro ⟨hk, ⟨j, hj, he⟩, hf, hp⟩
    obtain ⟨u, hu, hw⟩ := hf.index
    refine ⟨(w.choice, j, u), ?_, ?_⟩
    · simp only [joint, he, hw]
      exact mul_pos hk (mul_pos hj hp)
    · simp only [joint, he, hu]
  · rintro ⟨i, hi, rfl⟩
    exact occurs_of_positive P π μ i hi

/-- The physical caps hold even if the analysis discarded this path earlier. -/
theorem joint_caps (i : Index κ ι H) :
    calls ((joint P π μ).sample i).path.log ≤ d ∧
    signals ((joint P π μ).sample i).path.log ≤ H :=
  (follows P (π.sample i.2.1) (μ.sample i.1) i.2.2).caps

end

end SFM.PolicyTrace
