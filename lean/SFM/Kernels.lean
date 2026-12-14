module

public import SFM.Transfer
public import SFM.Core
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field

/-!
# Eliminating adaptive binary signals

The prior-dependent policy sees the original replies and the outcomes of
its binary signals. Their exact biases can depend on the real input. After
the policy is fixed, a larger reply may be used to simulate those signals
with a finite independent tape. The larger reply never changes the policy's
update rule. The two indices of `Policy` bound queries and signals separately.

The proof first compares success probabilities on each input. It then fixes
both independent tapes by averaging for one finite prior. Finally
`SFM.Transfer.finite_transfer` gives a single dyadic mixture for all inputs.

`kernel_transfer` uses any finite simulation with a uniform error guarantee.
`finite_sign_transfer` builds an abstract finite comparison menu from bounded
histories. `sfm_transfer` specializes the result to submodular real tables
and constructs the comparisons as supported rational affine forms. Its
finite-prior success hypothesis `Bayes` remains an input to the theorem.
-/

@[expose] public section

namespace SFM.Kernels

open Finset SFM.Transfer
open scoped Classical

noncomputable section

variable {Ω Code Q A R Y U : Type} {S : List Q → Type}

/-- Signal labels may depend on the addresses paid for, most recent first.
A signal consumes one unit of the signal budget and no query. -/
inductive Policy (Q R Y : Type) (S : List Q → Type) : List Q → ℕ → ℕ → Type
  | output {seen d H} (y : Y) : Policy Q R Y S seen d H
  | query {seen d H} (q : Q) (next : R → Policy Q R Y S (q :: seen) d H) :
      Policy Q R Y S seen (d + 1) H
  | signal {seen d H} (s : S seen) (next : Bool → Policy Q R Y S seen d H) :
      Policy Q R Y S seen d (H + 1)

variable {seen : List Q} {d H : ℕ}

/-- Probability that a specified signal returns true. -/
abbrev Bias (Ω Q : Type) (S : List Q → Type) :=
  Ω → (seen : List Q) → S seen → ℝ

/-- The signature `tag` determines validity and the enlarged replies `obs`.
The policy originally sees only `read` applied to such a reply. Before any
queries the enlarged reply must be constant. Only the exact signal kernel
`prob` is allowed to use the input directly. -/
structure Problem (Ω Code Q A R Y : Type) (S : List Q → Type) where
  tag : Ω → Code
  obs : Code → List Q → A
  start : A
  start_eq : ∀ x, obs (tag x) [] = start
  read : List Q → A → R
  valid : Code → Y → Prop
  prob : Bias Ω Q S
  bounds : ∀ x h s, 0 ≤ prob x h s ∧ prob x h s ≤ 1

variable (P : Problem Ω Code Q A R Y S)

/-- Binary reward, also used to measure the performance of a frozen plan. -/
def reward (c : Code) (y : Y) : ℝ := if P.valid c y then 1 else 0

/-- Expectation under a single binary signal. -/
def mix (p : ℝ) (f : Bool → ℝ) := p * f true + (1 - p) * f false

/-- Run a fixed policy with a given kernel, keeping the original replies. -/
def chance (k : Bias Ω Q S) (x : Ω) :
    {seen : List Q} → {d H : ℕ} → Policy Q R Y S seen d H → ℝ
  | _, _, _, .output y => reward P (P.tag x) y
  | h, _, _, .query q next =>
    chance k x (next (P.read (q :: h) (P.obs (P.tag x) (q :: h))))
  | h, _, _, .signal s next => mix (k x h s) (fun b => chance k x (next b))

theorem chance_bounds (x : Ω) (t : Policy Q R Y S seen d H) :
    0 ≤ chance P P.prob x t ∧ chance P P.prob x t ≤ 1 := by
  induction t with
  | output y =>
    simp only [chance, reward]
    split <;> simp
  | query q next ih =>
    rw [chance]
    exact ih _
  | @signal h _ _ s next ih =>
    obtain ⟨hp, hp'⟩ := P.bounds x h s
    rw [chance, mix]
    constructor
    · exact add_nonneg (mul_nonneg hp (ih true).1)
        (mul_nonneg (sub_nonneg.mpr hp') (ih false).1)
    · linarith [mul_le_mul_of_nonneg_left (ih true).2 hp,
        mul_le_mul_of_nonneg_left (ih false).2 (sub_nonneg.mpr hp')]

private theorem mix_error {p q ε δ : ℝ} {f g : Bool → ℝ}
    (hq : 0 ≤ q ∧ q ≤ 1) (hpq : |q - p| ≤ δ)
    (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) (hfg : ∀ b, |g b - f b| ≤ ε) :
    |mix q g - mix p f| ≤ ε + δ := by
  refine le_trans (abs_sub_le _ (mix q f) _) (add_le_add ?_ ?_)
  · have h₁ := abs_sub_le_iff.mp (hfg true)
    have h₀ := abs_sub_le_iff.mp (hfg false)
    have hn := sub_nonneg.mpr hq.2
    unfold mix
    exact abs_sub_le_iff.mpr ⟨
      by linarith [mul_le_mul_of_nonneg_left h₁.1 hq.1, mul_le_mul_of_nonneg_left h₀.1 hn],
      by linarith [mul_le_mul_of_nonneg_left h₁.2 hq.1, mul_le_mul_of_nonneg_left h₀.2 hn]⟩
  · have hb : |f true - f false| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [(hf true).2, (hf false).1],
        by linarith [(hf false).2, (hf true).1]⟩
    rw [show mix q f - mix p f = (q - p) * (f true - f false) by unfold mix; ring, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans hpq

/-- Uniform change in success from replacing a kernel only after fixing
the whole tree. No independence of the visited nodes is required. -/
theorem chance_error {k : Bias Ω Q S} {δ : ℝ} (hδ : 0 ≤ δ)
    (hk : ∀ x h s, 0 ≤ k x h s ∧ k x h s ≤ 1)
    (hclose : ∀ x h s, |k x h s - P.prob x h s| ≤ δ)
    (x : Ω) (t : Policy Q R Y S seen d H) :
    |chance P k x t - chance P P.prob x t| ≤ (H : ℝ) * δ := by
  induction t with
  | output y =>
    simpa only [chance, sub_self, abs_zero] using mul_nonneg (Nat.cast_nonneg _) hδ
  | query q next ih =>
    rw [chance, chance]
    exact ih _
  | @signal h _ H s next ih =>
    rw [chance, chance, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact mix_error (hk x h s) (hclose x h s) (fun b => chance_bounds P x (next b)) ih

/-! ## Independent finite tapes -/

/-- Uniform average on one finite tape space. -/
def avg {T : Type} [Fintype T] (f : T → ℝ) : ℝ :=
  (∑ t, f t) / Fintype.card T

private theorem avg_const {T : Type} [Fintype T] [Nonempty T] (a : ℝ) :
    avg (fun _ : T => a) = a := by
  have h : (Fintype.card T : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [avg, sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ h]

private theorem avg_le {T : Type} [Fintype T] {f g : T → ℝ}
    (h : ∀ t, f t ≤ g t) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun t _ => h t)) (Nat.cast_nonneg _)

private theorem avg_mix [Fintype U] [Nonempty U] (bit : U → Bool) (f : Bool → ℝ) :
    avg (fun u => f (bit u)) = mix (avg (fun u => if bit u then 1 else 0)) f := by
  have he (u : U) : f (bit u) =
      (if bit u then (1 : ℝ) else 0) * (f true - f false) + f false := by
    cases bit u <;> simp
  simp_rw [he]
  rw [avg, sum_add_distrib, ← sum_mul, add_div, ← div_mul_eq_mul_div,
    show (∑ _ : U, f false) / (Fintype.card U : ℝ) = f false from avg_const _]
  unfold mix avg
  ring

/-- Splitting a tape into its next symbol and the independent unused suffix. -/
private theorem avg_cons [Fintype U] (f : (Fin (H + 1) → U) → ℝ) :
    avg f = avg (fun u : U => avg (fun us : Fin H → U => f (Fin.cons u us))) := by
  let e : U × (Fin H → U) ≃ (Fin (H + 1) → U) := Fin.consEquiv (fun _ => U)
  have he : (∑ z : U × (Fin H → U), f (Fin.cons z.1 z.2)) = ∑ t, f t :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  unfold avg
  rw [← he, ← Fintype.card_congr e, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    mul_comm (Fintype.card U : ℝ), div_mul_eq_div_div, ← sum_div]

/-- A simulator may inspect only the current enlarged reply, the chosen
signal label, the paid addresses and one fresh tape symbol. -/
abbrev Coin (Q A U : Type) (S : List Q → Type) :=
  (seen : List Q) → A → S seen → U → Bool

variable (coin : Coin Q A U S)

/-- Probability of true under a uniform fresh symbol. -/
def rounded [Fintype U] : Bias Ω Q S :=
  fun x h s => avg (fun u => if coin h (P.obs (P.tag x) h) s u then 1 else 0)

theorem rounded_bounds [Fintype U] [Nonempty U] (x : Ω) (h : List Q) (s : S h) :
    0 ≤ rounded P coin x h s ∧ rounded P coin x h s ≤ 1 := by
  constructor
  · rw [← avg_const (T := U) 0]
    exact avg_le (fun _ => by split <;> simp)
  · rw [← avg_const (T := U) 1]
    exact avg_le (fun _ => by split <;> simp)

/-- Fix the entire finite tape. The result is a pure plan with the same
worst-case query cap. A simulated signal is resolved locally before the
next action, including when several signals occur without an intervening query. -/
def freeze :
    {seen : List Q} → {d H : ℕ} → Policy Q R Y S seen d H →
      A → (Fin H → U) → Plan Q A Y d
  | _, _, _, .output y, _, _ => .output y
  | h, _, _, .query q next, _, tape =>
    .query q (fun a => freeze (next (P.read (q :: h) a)) a tape)
  | h, _, _, .signal s next, a, tape =>
    freeze (next (coin h a s (tape 0))) a (fun i => tape i.succ)

/-- Averaging the pure plans reproduces the adaptive rounded law exactly. -/
theorem freeze_avg [Fintype U] [Nonempty U] (x : Ω) (t : Policy Q R Y S seen d H) :
    avg (fun tape => reward P (P.tag x)
      (run P.obs (P.tag x) seen (freeze P coin t (P.obs (P.tag x) seen) tape))) =
      chance P (rounded P coin) x t := by
  induction t with
  | output y =>
    simp only [freeze, run, chance, avg_const]
  | query q next ih =>
    simp only [freeze, run, chance]
    exact ih _
  | @signal h d H s next ih =>
    rw [avg_cons, chance]
    simp only [freeze, Fin.cons_zero, Fin.cons_succ, ih]
    exact avg_mix (coin h (P.obs (P.tag x) h) s)
      (fun b => chance P (rounded P coin) x (next b))

/-- Performance of a pure plan on one actual input. -/
def score (t : Plan Q A Y d) (x : Ω) : ℝ :=
  reward P (P.tag x) (run P.obs (P.tag x) [] t)

/-- Uniform on-input cost of final-only rounding and tape freezing. -/
theorem freeze_error [Fintype U] [Nonempty U] {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ x h s, |rounded P coin x h s - P.prob x h s| ≤ δ)
    (x : Ω) (t : Policy Q R Y S [] d H) :
    |avg (fun tape => score P (freeze P coin t P.start tape) x) -
      chance P P.prob x t| ≤ (H : ℝ) * δ := by
  unfold score
  rw [← P.start_eq x, freeze_avg]
  exact chance_error P hδ (rounded_bounds P coin) hclose x t

/-! ## Fixing both tapes for one prior -/

/-- A finitely supported law. Repeated outcomes and zero weights are allowed.
The same representation handles the input prior and the independent choice of policy. -/
structure Law (T ι : Type) [Fintype ι] where
  sample : ι → T
  weight : ι → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

variable {T ι : Type} [Fintype ι]

/-- Expectation of a real-valued test under a finite law. -/
def Law.mean (π : Law T ι) (f : T → ℝ) : ℝ :=
  ∑ i, π.weight i * f (π.sample i)

theorem Law.exists_ge (π : Law T ι) (f : T → ℝ) : ∃ t, π.mean f ≤ f t := by
  have hn : (univ : Finset ι).Nonempty := by
    by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    have ht := π.total
    rw [he, sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => f (π.sample j)) hn
  refine ⟨π.sample i, ?_⟩
  calc
    π.mean f ≤ ∑ j, π.weight j * f (π.sample i) :=
      sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (π.nonneg j))
    _ = _ := by rw [← sum_mul, π.total, one_mul]

private theorem Law.mean_le_add (π : Law T ι) {f g : T → ℝ} {c : ℝ}
    (h : ∀ t, f t ≤ g t + c) : π.mean f ≤ π.mean g + c := by
  calc
    π.mean f ≤ ∑ i, π.weight i * (g (π.sample i) + c) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h (π.sample i)) (π.nonneg i))
    _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, π.total, one_mul, Law.mean]

private theorem Law.mean_avg [Fintype U] (π : Law T ι) (f : T → U → ℝ) :
    π.mean (fun t => avg (f t)) = avg (fun u => π.mean (fun t => f t u)) := by
  unfold Law.mean avg
  rw [sum_comm, sum_div]
  simp_rw [← mul_div_assoc, mul_sum]

private theorem exists_ge_avg [Fintype U] [Nonempty U] (f : U → ℝ) :
    ∃ u, avg f ≤ f u := by
  obtain ⟨u, _, hu⟩ := exists_max_image univ f univ_nonempty
  exact ⟨u, (avg_le (g := fun _ => f u) (fun v => hu v (mem_univ _))).trans_eq (avg_const _)⟩

/-- A prior may choose any finite lottery of policies. This lottery
is independent of the sampled input. Its policies still use exact biases. -/
def Bayes (d H : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (π : Law Ω ι), ∃ (n : ℕ) (μ : Law (Policy Q R Y S [] d H) (Fin n)),
    4 / 5 ≤ μ.mean (fun t => π.mean (fun x => chance P P.prob x t))

/-- Fix one independent policy and then one common signal tape. The same
pure plan is used for every input of the prior. -/
theorem fix_tapes [Fintype U] [Nonempty U] {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ x h s, |rounded P coin x h s - P.prob x h s| ≤ δ)
    (π : Law Ω ι) {κ : Type} [Fintype κ] (μ : Law (Policy Q R Y S [] d H) κ) :
    ∃ t : Plan Q A Y d,
      μ.mean (fun p => π.mean (fun x => chance P P.prob x p)) ≤
        π.mean (score P t) + H * δ := by
  obtain ⟨p, hp⟩ := μ.exists_ge (fun p => π.mean (fun x => chance P P.prob x p))
  let f (x : Ω) (a : Fin H → U) := score P (freeze P coin p P.start a) x
  obtain ⟨a, ha⟩ := exists_ge_avg (fun a => π.mean (fun x => f x a))
  refine ⟨freeze P coin p P.start a, hp.trans ?_⟩
  have h : ∀ x, chance P P.prob x p ≤ avg (f x) + H * δ := by
    intro x
    exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (freeze_error P coin hδ hclose x p)).2
  rw [← π.mean_avg f] at ha
  exact (π.mean_le_add h).trans (add_le_add_left ha _)

/-- From four-fifths success with exact kernels to at least 79 percent
success with a single deterministic, finite-observation plan for this prior. -/
theorem prior_plan [Fintype U] [Nonempty U] {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ x h s, |rounded P coin x h s - P.prob x h s| ≤ δ)
    (hbudget : (H : ℝ) * δ ≤ 1 / 100) (hb : Bayes P d H) (π : Law Ω ι) :
    ∃ t : Plan Q A Y d, 79 / 100 ≤ π.mean (score P t) := by
  obtain ⟨_, μ, hμ⟩ := hb ι π
  obtain ⟨t, ht⟩ := fix_tapes P coin hδ hclose π μ
  exact ⟨t, by linarith [hμ.trans ht]⟩

/-! ## Transfer to all inputs -/

private theorem score_as_loss (t : Plan Q A Y d) (x : Ω) :
    score P t x = 1 - (loss (succeeds P.tag P.obs P.valid) t x : ℝ) := by
  unfold score reward loss Transfer.succeeds
  split <;> simp

/-- Normalize integer weights to use the finite-prior guarantee. A zero
total needs only a default output, even if the set of inputs is empty. -/
theorem quarter [Nonempty Y] [Fintype U] [Nonempty U] {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ x h s, |rounded P coin x h s - P.prob x h s| ≤ δ)
    (hbudget : (H : ℝ) * δ ≤ 1 / 100) (hb : Bayes P d H) (sample : ι → Ω) :
    Quarter (fun (t : Plan Q A Y d) i => succeeds P.tag P.obs P.valid t (sample i)) := by
  intro w
  by_cases hz : ∑ i, w i = 0
  · have hw (i : ι) : w i = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i (mem_univ _)
    exact ⟨.output (Classical.choice inferInstance), by simp [hw]⟩
  let m : ℝ := (∑ i, w i : ℕ)
  have hm : 0 < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  let π : Law Ω ι :=
    { sample := sample
      weight := fun i => (w i : ℝ) / m
      nonneg := fun i => div_nonneg (Nat.cast_nonneg _) hm.le
      total := by rw [← sum_div, ← Nat.cast_sum]; exact div_self hm.ne' }
  obtain ⟨t, ht⟩ := prior_plan P coin hδ hclose hbudget hb π
  have ht' : 79 / 100 ≤ (∑ i, (w i : ℝ) * score P t (sample i)) / m := by
    simpa only [π, Law.mean, div_mul_eq_mul_div, ← sum_div] using ht
  have hh := (le_div_iff₀ hm).mp ht'
  simp only [score_as_loss, mul_sub, mul_one, sum_sub_distrib, m, Nat.cast_sum] at hh
  refine ⟨t, (Nat.cast_le (α := ℝ)).mp ?_⟩
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
  have hn : 0 ≤ ∑ i, (w i : ℝ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  simp only [loss] at hh ⊢
  linarith

/-- Finite-prior success with exact signals yields a dyadic mixture of pure
plans with a worst-case query cap and at least two-thirds success on every
input. No finite range is assumed for the exact biases. -/
theorem kernel_transfer [Finite Code] [Nonempty Y] [Fintype U] [Nonempty U]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ x h s, |rounded P coin x h s - P.prob x h s| ≤ δ)
    (hbudget : (H : ℝ) * δ ≤ 1 / 100) (hb : Bayes P d H) :
    ∃ (b : ℕ) (L : List (Plan Q A Y d)), L.length = 2 ^ b ∧
      ∀ x, 3 * misses (succeeds P.tag P.obs P.valid) L x ≤ L.length := by
  apply finite_transfer P.tag P.obs P.valid
  intro ι _ sample
  exact quarter P coin hδ hclose hbudget hb sample

/-! ## Implementing the rounding by threshold comparisons -/

/-- The thresholds are 1/N, ..., N/N. At 0 and 1 the signal is exact. -/
def threshold (N : ℕ) (p : ℝ) (u : Fin N) : Bool :=
  decide (((u.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) * p)

/-- Counting the accepted symbols gives lower grid rounding, including ties. -/
theorem threshold_mean (N : ℕ) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    avg (fun u : Fin N => if threshold N p u then 1 else 0) =
      (⌊(N : ℝ) * p⌋₊ : ℝ) / N := by
  have hm : 0 ≤ (N : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp.1
  have hle : ⌊(N : ℝ) * p⌋₊ ≤ N :=
    Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) hp.2)
  have he (u : Fin N) : (threshold N p u = true) = (u.val < ⌊(N : ℝ) * p⌋₊) := by
    rw [threshold, decide_eq_true_eq, ← Nat.le_floor_iff hm]
    rfl
  simp only [avg, he, sum_boole, Fin.card_filter_val_lt, min_eq_right hle, Fintype.card_fin]

/-- One fresh symbol costs at most the mesh in total variation. -/
theorem threshold_error {N : ℕ} [NeZero N] {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    |avg (fun u : Fin N => if threshold N p u then 1 else 0) - p| ≤ 1 / (N : ℝ) := by
  rw [threshold_mean N hp]
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hm : 0 ≤ (N : ℝ) * p := mul_nonneg hn.le hp.1
  have hi := Nat.floor_le hm
  have hj := Nat.lt_floor_add_one ((N : ℝ) * p)
  have hu : (⌊(N : ℝ) * p⌋₊ : ℝ) / N ≤ p := by
    rw [div_le_iff₀ hn, mul_comm p]
    exact hi
  have hl : p ≤ ((⌊(N : ℝ) * p⌋₊ : ℝ) + 1) / N := by
    rw [le_div_iff₀ hn, mul_comm p]
    exact hj.le
  rw [add_div] at hl
  exact abs_sub_le_iff.mpr ⟨by linarith [div_nonneg (show (0 : ℝ) ≤ 1 by simp) hn.le],
    by linarith⟩

/-- The only extra observation needed is the outcome of each threshold
test at the current paid addresses, at one fixed mesh for all priors. -/
theorem threshold_transfer [Finite Code] [Nonempty Y] {k : ℕ}
    (test : Coin Q A (Fin (2 ^ k)) S)
    (hread : ∀ x h s u,
      test h (P.obs (P.tag x) h) s u = threshold (2 ^ k) (P.prob x h s) u)
    (hsize : 100 * H ≤ 2 ^ k) (hb : Bayes P d H) :
    ∃ (b : ℕ) (L : List (Plan Q A Y d)), L.length = 2 ^ b ∧
      ∀ x, 3 * misses (succeeds P.tag P.obs P.valid) L x ≤ L.length := by
  have hn : 0 < ((2 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  apply kernel_transfer P test (H := H) (δ := 1 / ((2 ^ k : ℕ) : ℝ)) (by positivity) _ _ hb
  · intro x h s
    simp only [rounded, hread]
    exact threshold_error (P.bounds x h s)
  · rw [← mul_div_assoc, div_le_iff₀ hn]
    have hs := (Nat.cast_le (α := ℝ)).mpr hsize
    rw [Nat.cast_mul, Nat.cast_ofNat] at hs
    linarith

/-! ## Construction of a finite comparison menu

Only this section uses finiteness of the query, original reply, output and
signal alphabets. The original `Code` and `A` can now be infinite. The new
signature stores test results for all histories of length at most `d`. Its
reply exposes the original reply and the tests for just the actual history.
-/

/-- All possible lists of purchased addresses, including repetitions. -/
abbrev History (Q : Type) (d : ℕ) := {h : List Q // h.length ≤ d}

instance historyFinite [Finite Q] : Finite (History Q d) := by
  let _ := Fintype.ofFinite Q
  let decode : ((n : Fin (d + 1)) × (Fin n → Q)) → History Q d :=
    fun z => ⟨List.ofFn z.2, by rw [List.length_ofFn]; exact Nat.le_of_lt_succ z.1.isLt⟩
  apply Finite.of_surjective decode
  intro h
  exact ⟨⟨⟨h.val.length, Nat.lt_succ_of_le h.property⟩, h.val.get⟩,
    Subtype.ext (List.ofFn_get h.val)⟩

/-- All threshold results at all budget-feasible histories. -/
abbrev Tests (Q : Type) (S : List Q → Type) (d N : ℕ) :=
  (h : History Q d) → S h.val → Fin N → Bool

/-- Finite information sufficient for one row of the transfer game. -/
abbrev Signature (Q R Y : Type) (S : List Q → Type) (d N : ℕ) :=
  (Y → Bool) × (History Q d → R) × Tests Q S d N

/-- The additional test coordinates outside the current history are blank. -/
abbrev Reply (Q R : Type) (S : List Q → Type) (d N : ℕ) := R × Tests Q S d N

/-- Record all valid outputs, original replies and threshold comparisons. -/
def signature (d N : ℕ) (x : Ω) : Signature Q R Y S d N :=
  (fun y => decide (P.valid (P.tag x) y),
   fun h => P.read h.val (P.obs (P.tag x) h.val),
   fun h s => threshold N (P.prob x h.val s))

/-- Reveal only the information paid for. Histories longer than the query
cap have a fixed default. -/
def observe (d N : ℕ) (c : Signature Q R Y S d N) (h : List Q) : Reply Q R S d N :=
  (if e : h.length ≤ d then c.2.1 ⟨h, e⟩ else P.read [] P.start,
   fun k => if k.val = h then c.2.2 k else fun _ _ => false)

/-- Before the first query, no signal bias may vary with the input. -/
def ConstantStart : Prop := ∀ x y s, P.prob x [] s = P.prob y [] s

/-- The empty input space also has a default reply. -/
def initial (d N : ℕ) : Reply Q R S d N :=
  if e : Nonempty Ω then observe P d N (signature P d N (Classical.choice e)) []
  else (P.read [] P.start, fun _ _ _ => false)

theorem initial_eq (hc : ConstantStart P) (d N : ℕ) (x : Ω) :
    observe P d N (signature P d N x) [] = initial P d N := by
  rw [initial, dite_eq_left (show Nonempty Ω from ⟨x⟩)]
  apply Prod.ext
  · simp [observe, signature, P.start_eq]
  · funext k
    obtain ⟨h, hh⟩ := k
    by_cases he : h = []
    · subst h
      simp [observe, signature, hc x (Classical.choice (show Nonempty Ω from ⟨x⟩))]
    · simp [observe, he]

/-- Extend a problem with the finite comparison menu. Longer histories
cannot be reached, so we use zero for their signal biases. -/
def augment (hc : ConstantStart P) (d N : ℕ) :
    Problem Ω (Signature Q R Y S d N) Q (Reply Q R S d N) R Y S where
  tag := signature P d N
  obs := observe P d N
  start := initial P d N
  start_eq := initial_eq P hc d N
  read := fun _ a => a.1
  valid := fun c y => c.1 y = true
  prob := fun x h s => if h.length ≤ d then P.prob x h s else 0
  bounds := by
    intro x h s
    split
    · exact P.bounds x h s
    · simp

/-- Look up the test for just the chosen label and current tape symbol. -/
def lookup (Q R : Type) (S : List Q → Type) (d N : ℕ) :
    Coin Q (Reply Q R S d N) (Fin N) S :=
  fun h a s u => if e : h.length ≤ d then a.2 ⟨h, e⟩ s u else false

theorem lookup_eq (hc : ConstantStart P) (d N : ℕ) (x : Ω) (h : List Q) (s : S h) (u : Fin N) :
    lookup Q R S d N h ((augment P hc d N).obs ((augment P hc d N).tag x) h) s u =
      threshold N ((augment P hc d N).prob x h s) u := by
  by_cases he : h.length ≤ d
  · simp [lookup, augment, observe, signature, he]
  · simp [lookup, augment, threshold, he]
    positivity

/-- Exact performance remains unchanged after appending test coordinates
and discarding the answers at unreachable histories. -/
theorem chance_augment (hc : ConstantStart P) (D N : ℕ) (x : Ω)
    (t : Policy Q R Y S seen d H) (hd : seen.length + d ≤ D) :
    chance (augment P hc D N) (augment P hc D N).prob x t = chance P P.prob x t := by
  induction t with
  | output y =>
    simp [chance, reward, augment, signature]
  | @query h d H q next ih =>
    rw [chance, chance]
    have hu : (augment P hc D N).read (q :: h)
        ((augment P hc D N).obs ((augment P hc D N).tag x) (q :: h)) =
        P.read (q :: h) (P.obs (P.tag x) (q :: h)) := by
      simp [augment, observe, signature, show h.length + 1 ≤ D by omega]
    rw [hu]
    exact ih _ (by simp; omega)
  | @signal h d H s next ih =>
    rw [chance, chance]
    have hs : (augment P hc D N).prob x h s = P.prob x h s := by
      simp [augment, show h.length ≤ D by omega]
    rw [hs]
    exact congrArg (mix _) (funext (fun b => ih b hd))

/-- No posterior decisions are recomputed after adding the new comparisons. -/
theorem bayes_augment (hc : ConstantStart P) (N : ℕ) (hb : Bayes P d H) :
    Bayes (augment P hc d N) d H := by
  intro ι _ π
  obtain ⟨n, μ, hμ⟩ := hb ι π
  refine ⟨n, μ, ?_⟩
  have he (x : Ω) (t : Policy Q R Y S [] d H) :=
    chance_augment P hc d N x t (by simp)
  simp_rw [he]
  exact hμ

/-- A uniform dyadic ensemble over a concrete finite menu. At every
query only the original reply and threshold comparisons at the current
history are needed. Valid outputs can be arbitrary subsets of the finite
output alphabet, allowing ties. -/
theorem finite_sign_transfer [Finite Q] [Finite R] [Finite Y] [Nonempty Y]
    [∀ h, Finite (S h)] (hc : ConstantStart P) {k : ℕ} (hsize : 100 * H ≤ 2 ^ k)
    (hb : Bayes P d H) :
    ∃ (b : ℕ) (L : List (Plan Q (Reply Q R S d (2 ^ k)) Y d)), L.length = 2 ^ b ∧
      ∀ x, 3 * misses (succeeds (signature P d (2 ^ k)) (observe P d (2 ^ k))
        (fun c y => c.1 y = true)) L x ≤ L.length := by
  exact threshold_transfer (augment P hc d (2 ^ k)) (lookup Q R S d (2 ^ k))
    (lookup_eq P hc d (2 ^ k)) hsize (bayes_augment P hc (2 ^ k) hb)

/-- Both dyadic precisions exist a priori. The first controls the signal
simulation, the second is the number of fair bits for the final mixture. -/
theorem finite_sign_exists [Finite Q] [Finite R] [Finite Y] [Nonempty Y]
    [∀ h, Finite (S h)] (hc : ConstantStart P) (hb : Bayes P d H) :
    ∃ (k b : ℕ) (L : List (Plan Q (Reply Q R S d (2 ^ k)) Y d)),
      100 * H ≤ 2 ^ k ∧ L.length = 2 ^ b ∧
      ∀ x, 3 * misses (succeeds (signature P d (2 ^ k)) (observe P d (2 ^ k))
        (fun c y => c.1 y = true)) L x ≤ L.length := by
  have hsize : 100 * H ≤ 2 ^ (100 * H) := Nat.lt_two_pow_self.le
  obtain ⟨b, L, hl, hx⟩ := finite_sign_transfer P hc hsize hb
  exact ⟨100 * H, b, L, hsize, hl, hx⟩

/-! ## The finite action spaces -/

/-- With finite alphabets and both pathwise caps, there are only finitely
many different policies after the independent randomness is fixed.
The exact probabilities themselves are not part of a policy. -/
theorem policy_finite [Finite Q] [Finite R] [Finite Y] [∀ h, Finite (S h)] :
    Finite (Policy Q R Y S seen d H) := by
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite Y
  let _ : ∀ h, Fintype (S h) := fun _ => Fintype.ofFinite _
  induction d generalizing H seen with
  | zero =>
    induction H with
    | zero =>
      apply Finite.of_surjective (fun y : Y => Policy.output y)
      intro t
      cases t with
      | output y => exact ⟨y, rfl⟩
    | succ H ih =>
      let _ := @Fintype.ofFinite _ ih
      let decode : Y ⊕ S seen × (Bool → Policy Q R Y S seen 0 H) →
          Policy Q R Y S seen 0 (H + 1) :=
        Sum.elim Policy.output (fun z => .signal z.1 z.2)
      apply Finite.of_surjective decode
      intro t
      cases t with
      | output y => exact ⟨.inl y, rfl⟩
      | signal s next => exact ⟨.inr (s, next), rfl⟩
  | succ d ihd =>
    let _ : ∀ (n : ℕ) (q : Q), Fintype (Policy Q R Y S (q :: seen) d n) :=
      fun n q => @Fintype.ofFinite _ (ihd (seen := q :: seen) (H := n))
    induction H with
    | zero =>
      let decode : Y ⊕ ((q : Q) × (R → Policy Q R Y S (q :: seen) d 0)) →
          Policy Q R Y S seen (d + 1) 0 :=
        Sum.elim Policy.output (fun z => .query z.1 z.2)
      apply Finite.of_surjective decode
      intro t
      cases t with
      | output y => exact ⟨.inl y, rfl⟩
      | query q next => exact ⟨.inr ⟨q, next⟩, rfl⟩
    | succ H ih =>
      let _ := @Fintype.ofFinite _ ih
      let decode : Y ⊕ ((q : Q) × (R → Policy Q R Y S (q :: seen) d (H + 1))) ⊕
          S seen × (Bool → Policy Q R Y S seen (d + 1) H) →
          Policy Q R Y S seen (d + 1) (H + 1) :=
        Sum.elim Policy.output (Sum.elim (fun z => .query z.1 z.2) (fun z => .signal z.1 z.2))
      apply Finite.of_surjective decode
      intro t
      cases t with
      | output y => exact ⟨.inl y, rfl⟩
      | query q next => exact ⟨.inr (.inl ⟨q, next⟩), rfl⟩
      | signal s next => exact ⟨.inr (.inr (s, next)), rfl⟩

/-- The set of frozen pure plans is also finite. -/
theorem plan_finite [Finite Q] [Finite A] [Finite Y] : Finite (Plan Q A Y d) := by
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite Y
  induction d with
  | zero =>
    apply Finite.of_surjective (fun y : Y => Plan.output y)
    intro t
    cases t with
    | output y => exact ⟨y, rfl⟩
  | succ d ih =>
    let _ := @Fintype.ofFinite _ ih
    let decode : Y ⊕ Q × (A → Plan Q A Y d) → Plan Q A Y (d + 1) :=
      Sum.elim Plan.output (fun z => .query z.1 z.2)
    apply Finite.of_surjective decode
    intro t
    cases t with
    | output y => exact ⟨.inl y, rfl⟩
    | query q next => exact ⟨.inr (q, next), rfl⟩

/-! ## Rational affine measurements on real tables

The previous construction works for abstract bit kernels. Here we make the
allowed tests and their supports explicit. The final plan can read only signs
of rational affine forms on entries it has paid for, including at a zero or
invalid denominator. The prior is allowed to use arbitrary real tables.
-/

/-- Rational affine form on a finite value table. -/
structure Form (Q : Type) where
  constant : ℚ
  coeff : Q → ℚ

/-- All nonzero coefficients belong to queried entries. -/
def Form.Supported (a : Form Q) (h : List Q) : Prop :=
  ∀ q, q ∉ h → a.coeff q = 0

/-- Rational linear combinations of forms. -/
def Form.combine (a b : Form Q) (u v : ℚ) : Form Q :=
  ⟨u * a.constant + v * b.constant, fun q => u * a.coeff q + v * b.coeff q⟩

theorem Form.combine_supported {a b : Form Q} {h : List Q}
    (ha : a.Supported h) (hb : b.Supported h) (u v : ℚ) :
    (a.combine b u v).Supported h := by
  intro q hq
  simp [Form.combine, ha q hq, hb q hq]

/-- A ratio request always has a numerator and a denominator. -/
structure Ratio (Q : Type) where
  num : Form Q
  den : Form Q

/-- Both forms must be supported. -/
def Ratio.Supported (r : Ratio Q) (h : List Q) : Prop :=
  r.num.Supported h ∧ r.den.Supported h

/-- The guard testing numerator at most denominator. -/
def Ratio.slack (r : Ratio Q) : Form Q := r.den.combine r.num 1 (-1)

/-- The sign of this form implements a threshold test with no division. -/
def Ratio.cut (r : Ratio Q) (N : ℕ) (u : Fin N) : Form Q :=
  r.num.combine r.den N (-((u.val + 1 : ℕ) : ℚ))

theorem Ratio.extra_supported {r : Ratio Q} {h : List Q} (hr : r.Supported h) (N : ℕ) :
    r.slack.Supported h ∧ ∀ u, (r.cut N u).Supported h :=
  ⟨Form.combine_supported hr.2 hr.1 _ _, fun _ => Form.combine_supported hr.1 hr.2 _ _⟩

section Tables

variable [Fintype Q]

/-- Evaluation involves no discretization of oracle replies. -/
def Form.eval (a : Form Q) (x : Q → ℝ) : ℝ :=
  (a.constant : ℝ) + ∑ q, (a.coeff q : ℝ) * x q

theorem Form.eval_combine (a b : Form Q) (u v : ℚ) (x : Q → ℝ) :
    (a.combine b u v).eval x = (u : ℝ) * a.eval x + (v : ℝ) * b.eval x := by
  simp only [Form.eval, Form.combine, Rat.cast_add, Rat.cast_mul, add_mul,
    sum_add_distrib, mul_add, mul_sum, mul_assoc]
  ring

theorem Form.eval_congr {a : Form Q} {h : List Q} {x y : Q → ℝ}
    (ha : a.Supported h) (he : ∀ q ∈ h, x q = y q) : a.eval x = a.eval y := by
  unfold Form.eval
  congr 1
  apply sum_congr rfl
  intro q _
  by_cases hq : q ∈ h
  · rw [he q hq]
  · simp [ha q hq]

/-- True with probability A/B if the arguments are valid, zero otherwise. -/
def Ratio.prob (r : Ratio Q) (x : Q → ℝ) : ℝ :=
  if 0 ≤ r.num.eval x ∧ 0 < r.den.eval x ∧ r.num.eval x ≤ r.den.eval x
  then r.num.eval x / r.den.eval x else 0

theorem Ratio.prob_bounds (r : Ratio Q) (x : Q → ℝ) :
    0 ≤ r.prob x ∧ r.prob x ≤ 1 := by
  unfold Ratio.prob
  split
  · next h => exact ⟨div_nonneg h.1 h.2.1.le, (div_le_one h.2.1).mpr h.2.2⟩
  · simp

theorem Ratio.prob_congr {r : Ratio Q} {h : List Q} {x y : Q → ℝ}
    (hr : r.Supported h) (he : ∀ q ∈ h, x q = y q) : r.prob x = r.prob y := by
  simp only [Ratio.prob, Form.eval_congr hr.1 he, Form.eval_congr hr.2 he]

/-- Three guard signs and one sign for every possible fresh symbol. -/
abbrev Checks (N : ℕ) := Bool × Bool × Bool × (Fin N → Bool)

/-- Every evaluated quantity is the value of a rational affine form. -/
def Ratio.checks (r : Ratio Q) (N : ℕ) (x : Q → ℝ) : Checks N :=
  (decide (0 ≤ r.num.eval x), decide (0 < r.den.eval x),
   decide (0 ≤ r.slack.eval x), fun u => decide (0 ≤ (r.cut N u).eval x))

/-- Decode one bit using only stored sign results. -/
def accept {N : ℕ} (a : Checks N) (u : Fin N) : Bool :=
  if a.1 = true ∧ a.2.1 = true ∧ a.2.2.1 = true then a.2.2.2 u else false

theorem Ratio.accept_eq (r : Ratio Q) (N : ℕ) (x : Q → ℝ) (u : Fin N) :
    accept (r.checks N x) u = threshold N (r.prob x) u := by
  have hs : r.slack.eval x = r.den.eval x - r.num.eval x := by
    simp [Ratio.slack, Form.eval_combine, sub_eq_add_neg]
  have ht : (r.cut N u).eval x =
      (N : ℝ) * r.num.eval x - ((u.val + 1 : ℕ) : ℝ) * r.den.eval x := by
    simp [Ratio.cut, Form.eval_combine, sub_eq_add_neg]
    ring
  simp only [accept, Ratio.checks, decide_eq_true_eq, hs, ht, sub_nonneg, threshold, Ratio.prob]
  split
  · next h => simp only [← mul_div_assoc, le_div_iff₀ h.2.1]
  · simp
    positivity

theorem Ratio.checks_congr {r : Ratio Q} {h : List Q} {x y : Q → ℝ}
    (hr : r.Supported h) (he : ∀ q ∈ h, x q = y q) (N : ℕ) :
    r.checks N x = r.checks N y := by
  obtain ⟨hs, hc⟩ := Ratio.extra_supported hr N
  simp only [Ratio.checks, Form.eval_congr hr.1 he, Form.eval_congr hr.2 he,
    Form.eval_congr hs he, fun u => Form.eval_congr (hc u) he]

end Tables

/-- A finite set of forms and a finite set of ratios, fixed before the prior.
Their index types will be assumed finite in the transfer theorem. -/
structure Menu (Q I J : Type) where
  form : I → Form Q
  ratio : J → Ratio Q

namespace Menu

variable {I J : Type} (M : Menu Q I J)

/-- A policy can only request a ratio supported on its current history. -/
abbrev Label (h : List Q) := {j : J // (M.ratio j).Supported h}

/-- The pair of weak inequalities encodes a three-valued sign. -/
abbrev Signs (I : Type) := I → Bool × Bool

/-- All new observations are also sign tests. -/
abbrev Full (I J : Type) (N : ℕ) := Signs I × (J → Checks N)

/-- Remove every original test using even one unqueried entry. -/
def restrictSigns (h : List Q) (a : Signs I) : Signs I :=
  fun i => if (M.form i).Supported h then a i else (false, false)

/-- Remove the additional tests for ratios currently unavailable. -/
def restrictFull {N : ℕ} (h : List Q) (a : Full I J N) : Full I J N :=
  (M.restrictSigns h a.1,
    fun j => if (M.ratio j).Supported h then a.2 j else (false, false, false, fun _ => false))

variable [Fintype Q]

/-- The original observation list evaluated on the full input. -/
def signs (x : Q → ℝ) : Signs I :=
  fun i => (decide (0 ≤ (M.form i).eval x), decide ((M.form i).eval x ≤ 0))

/-- Evaluate the finite enlarged list. -/
def full (N : ℕ) (x : Q → ℝ) : Full I J N :=
  (M.signs x, fun j => (M.ratio j).checks N x)

/-- The reply to a pure query tree, in terms of rational affine sign tests. -/
def reply (N : ℕ) (x : Q → ℝ) (h : List Q) : Full I J N :=
  M.restrictFull h (M.full N x)

theorem signs_congr {h : List Q} {x y : Q → ℝ} (he : ∀ q ∈ h, x q = y q) :
    M.restrictSigns h (M.signs x) = M.restrictSigns h (M.signs y) := by
  funext i
  by_cases hs : (M.form i).Supported h
  · simp [restrictSigns, hs, signs, Form.eval_congr hs he]
  · simp [restrictSigns, hs]

theorem reply_congr (N : ℕ) {h : List Q} {x y : Q → ℝ} (he : ∀ q ∈ h, x q = y q) :
    M.reply N x h = M.reply N y h := by
  apply Prod.ext
  · exact M.signs_congr he
  · funext j
    by_cases hs : (M.ratio j).Supported h
    · simp [reply, restrictFull, full, hs, Ratio.checks_congr hs he N]
    · simp [reply, restrictFull, hs]

/-- An explicit implementation of the enlarged reply, setting all other
table entries to zero. It requires no access to the hidden entries. -/
def paidReply (N : ℕ) (x : Q → ℝ) (h : List Q) : Full I J N :=
  M.reply N (fun q => if q ∈ h then x q else 0) h

theorem paidReply_eq (N : ℕ) (x : Q → ℝ) (h : List Q) :
    M.paidReply N x h = M.reply N x h := by
  exact M.reply_congr N (fun q hq => by simp [hq])

variable (legal : (Q → ℝ) → Prop)

/-- Exact minimization on any specified class of real tables. -/
def exactProblem :
    Problem {x // legal x} (Q → ℝ) Q (Signs I) (Signs I) Q M.Label where
  tag := Subtype.val
  obs := fun x h => M.restrictSigns h (M.signs x)
  start := M.restrictSigns [] (M.signs 0)
  start_eq := fun _ => M.signs_congr (by simp)
  read := fun _ a => a
  valid := fun x y => ∀ q, x y ≤ x q
  prob := fun x _ s => (M.ratio s.val).prob x.val
  bounds := fun x _ s => (M.ratio s.val).prob_bounds x.val

/-- The global signature stores the set of valid outputs and all test
answers. Only signed comparisons at queried addresses are revealed. -/
def gridProblem (N : ℕ) :
    Problem {x // legal x} ((Q → Bool) × Full I J N) Q (Full I J N) (Signs I) Q M.Label where
  tag := fun x => (fun y => decide (∀ q, x.val y ≤ x.val q), M.full N x.val)
  obs := fun c h => M.restrictFull h c.2
  start := M.reply N 0 []
  start_eq := fun _ => M.reply_congr N (by simp)
  read := fun _ a => a.1
  valid := fun c y => c.1 y = true
  prob := fun x _ s => (M.ratio s.val).prob x.val
  bounds := fun x _ s => (M.ratio s.val).prob_bounds x.val

/-- Decode each requested bit from the current supported signs. -/
def test (N : ℕ) : Coin Q (Full I J N) (Fin N) M.Label :=
  fun _ a s u => accept (a.2 s.val) u

theorem test_eq (N : ℕ) (x : {x // legal x}) (h : List Q) (s : M.Label h) (u : Fin N) :
    M.test N h ((M.gridProblem legal N).obs ((M.gridProblem legal N).tag x) h) s u =
      threshold N ((M.gridProblem legal N).prob x h s) u := by
  simp only [test, gridProblem, restrictFull, full, ite_eq_left s.property]
  exact Ratio.accept_eq _ _ _ _

theorem chance_grid (N : ℕ) (x : {x // legal x}) (t : Policy Q (Signs I) Q M.Label seen d H) :
    chance (M.gridProblem legal N) (M.gridProblem legal N).prob x t =
      chance (M.exactProblem legal) (M.exactProblem legal).prob x t := by
  induction t with
  | output y =>
    by_cases hv : ∀ q, x.val y ≤ x.val q <;> simp [chance, reward, gridProblem, exactProblem, hv]
  | query q next ih =>
    rw [chance, chance]
    exact ih _
  | signal s next ih =>
    rw [chance, chance]
    exact congrArg (mix _) (funext ih)

theorem bayes_grid (N : ℕ) (hb : Bayes (M.exactProblem legal) d H) :
    Bayes (M.gridProblem legal N) d H := by
  intro ι _ π
  obtain ⟨n, μ, hμ⟩ := hb ι π
  exact ⟨n, μ, by simp_rw [M.chance_grid legal N]; exact hμ⟩

/-- The observation function on a global signature gives exactly the same
execution as evaluating the paid signs directly on the original table. -/
theorem run_paid (N : ℕ) (x : {x // legal x}) (h : List Q) (t : Plan Q (Full I J N) Q d) :
    run (M.gridProblem legal N).obs ((M.gridProblem legal N).tag x) h t =
      run (M.paidReply N) x.val h t := by
  induction t generalizing h with
  | output y => rfl
  | query q next ih =>
    rw [run, run, M.paidReply_eq]
    exact ih _ _

/-- The dyadic distribution returned here is entirely over pure plans
using only signs on queried entries. The conclusion tests minimization
against every coordinate of the real table. -/
theorem affine_transfer [Nonempty Q] [Finite I] [Finite J]
    {k : ℕ} (hsize : 100 * H ≤ 2 ^ k) (hb : Bayes (M.exactProblem legal) d H) :
    ∃ (b : ℕ) (L : List (Plan Q (Full I J (2 ^ k)) Q d)), L.length = 2 ^ b ∧
      ∀ x : {x // legal x}, 3 * misses
        (fun t y => ∀ q, y.val (run (M.paidReply (2 ^ k)) y.val [] t) ≤ y.val q)
        L x ≤ L.length := by
  obtain ⟨b, L, hl, hx⟩ := threshold_transfer (M.gridProblem legal (2 ^ k))
    (M.test (2 ^ k)) (M.test_eq legal (2 ^ k)) hsize (M.bayes_grid legal (2 ^ k) hb)
  refine ⟨b, L, hl, ?_⟩
  have he (N : ℕ) (t : Plan Q (Full I J N) Q d) (x : {x // legal x}) :
      succeeds (M.gridProblem legal N).tag (M.gridProblem legal N).obs
        (M.gridProblem legal N).valid t x =
      (∀ q, x.val (run (M.paidReply N) x.val [] t) ≤ x.val q) := by
    rw [Transfer.succeeds, M.run_paid]
    simp [gridProblem]
  simp_rw [funext (fun t => funext (fun x => he (2 ^ k) t x))] at hx
  exact hx

end Menu

/-- Exact SFM specialization. The only algorithmic hypothesis is the
finite-prior success claim for the given original sign and ratio menus.
The resulting mixture uses fair bits and has a pathwise cap of `d` queries.
No normalization, uniqueness or positive gap is assumed. -/
theorem sfm_transfer {α I J : Type} [DecidableEq α] [Fintype α] [Finite I] [Finite J]
    (M : Menu (Finset α) I J) (hb : Bayes (M.exactProblem IsSubmodular) d H) :
    ∃ (k b : ℕ) (L : List (Plan (Finset α) (Menu.Full I J (2 ^ k)) (Finset α) d)),
      100 * (H + 1) < 2 ^ k ∧ L.length = 2 ^ b ∧
      ∀ x : {f : Finset α → ℝ // IsSubmodular f}, 3 * misses
        (fun t y => IsMinimizer y.val (run (M.paidReply (2 ^ k)) y.val [] t)) L x ≤ L.length := by
  let k := 100 * (H + 1)
  have hk : 100 * (H + 1) < 2 ^ k := Nat.lt_two_pow_self
  obtain ⟨b, L, hl, hx⟩ := M.affine_transfer IsSubmodular (k := k) (by omega) hb
  exact ⟨k, b, L, hk, hl, hx⟩

end

end SFM.Kernels
