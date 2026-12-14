module

public import SFM.TickFields
public import SFM.TickProcess

/-!
# Simultaneous clocks for posterior membership bits

The value of a clock at index `t` records the tick on the transition from
`t` to `t + 1`. Thus an interval `(u, v]` has transition indices `u ≤ t < v`.
The endpoints of a pair use separate clocks and may restart at different
times. The expected total counts ticks with multiplicity across labels.
-/

@[expose] public section

namespace SFM.Ticks.History

open Finset Movement Resample

noncomputable section

variable {Ω ι T : Type*} [Fintype Ω] (H : History Ω T)

/-- Disagreement and signed contrast under the current posterior. -/
def frame (X : ι → Ω → Bool) (t : ℕ) (a : Ω) : Frame ι :=
  Frame.ofWeights X (kernel H.μ (H.info t) a) (kernel_nonneg H.μ (H.info t) a)

theorem frame_d (X : ι → Ω → Bool) (t : ℕ) (a : Ω) (i j : ι) :
    (H.frame X t a).d i j = prob (kernel H.μ (H.info t) a) (fun b => X i b ≠ X j b) := by
  simp only [frame, Frame.ofWeights, gap_eq, true_and]

theorem frame_b (X : ι → Ω → Bool) (t : ℕ) (a : Ω) (i j : ι) :
    (H.frame X t a).b i j =
      bit (X i) (kernel H.μ (H.info t) a) - bit (X j) (kernel H.μ (H.info t) a) :=
  Frame.ofWeights_contrast X _ (kernel_nonneg H.μ (H.info t) a) i j

variable [Fintype ι]

/-- A separate watch for each label, at a single distance scale. -/
def clock (s : ℕ) (D r : ℝ) (X : ι → Ω → Bool) (i : ι) (t : ℕ) (a : Ω) : ℝ :=
  H.tick (Frame.plusField X D i) (Frame.minusField X D i) s (Frame.threshold s r) t a

theorem clock_binary (s : ℕ) (D r : ℝ) (X : ι → Ω → Bool) (i : ι) (t : ℕ) (a : Ω) :
    H.clock s D r X i t a = 0 ∨ H.clock s D r X i t a = 1 := by
  unfold clock tick
  split <;> simp

/-- A tick is determined by the transcript available at that transition. -/
theorem clock_fiber (s : ℕ) (D r : ℝ) (X : ι → Ω → Bool) (i : ι) (t : ℕ)
    {a b : Ω} (he : H.info (t + 1) a = H.info (t + 1) b) :
    H.clock s D r X i t a = H.clock s D r X i t b := by
  let P := Frame.plusField X D i
  let Q := Frame.minusField X D i
  let τ := Frame.threshold s r
  have hs := H.start_eq P Q s τ t (H.refines t a b he)
  have ht := Nat.le.step (H.start_le P Q s τ t b)
  change H.tick P Q s τ t a = H.tick P Q s τ t b
  rw [tick, tick, hs, distance, distance, H.read_eq P ht he, H.read_eq Q ht he,
    H.read_eq P le_rfl he, H.read_eq Q le_rfl he]

/-- The two posterior rows are precisely the two coordinates of the frame
at each time on every path with positive prior mass. -/
theorem cost_eq_distance (s : ℕ) (D : ℝ) (X : ι → Ω → Bool) (i : ι) (t j : ℕ)
    {a : Ω} (ha : 0 < H.μ.p a) :
    Frame.cost s D (H.frame X t a) (H.frame X j a) i =
      H.distance (Frame.plusField X D i) (Frame.minusField X D i) s t j a := by
  rw [frame, frame, Frame.cost, ← Frame.posterior_tplus X D i H.μ (H.info t) ha,
    ← Frame.posterior_tminus X D i H.μ (H.info t) ha,
    ← Frame.posterior_tplus X D i H.μ (H.info j) ha,
    ← Frame.posterior_tminus X D i H.μ (H.info j) ha]
  rfl

private theorem interval_control (X : ι → Ω → Bool) {s u v : ℕ} {D r : ℝ} {i : ι}
    {a : Ω} (ha : 0 < H.μ.p a) (hr : 0 < r)
    (hsilent : ∀ t, u ≤ t → t < v → H.clock s D r X i t a = 0) :
    ∃ A : Frame ι, ∀ j, u ≤ j → j ≤ v →
      Frame.cost s D A (H.frame X j a) i ≤ Frame.threshold s r := by
  let P := Frame.plusField X D i
  let Q := Frame.minusField X D i
  let τ := Frame.threshold s r
  refine ⟨H.frame X (H.start P Q s τ u a) a, fun j huj hjv => ?_⟩
  rw [H.cost_eq_distance s D X i _ _ ha]
  exact (H.silent P Q s τ (Frame.threshold_pos s hr) huj
    (fun t ht ht' => hsilent t ht (ht'.trans_le hjv))).le

/-- For every pair and every interval on the same positive-mass path,
one close encounter suffices in the absence of endpoint ticks. -/
theorem pathwise (X : ι → Ω → Bool) {s u w v : ℕ} {D r : ℝ} {i j : ι} {a : Ω}
    (hD : 0 < D) (hr : 0 < r) (hr₁ : r ≤ 1) (hs : 1 ≤ s)
    (hn : Fintype.card ι ≤ 2 ^ (s ^ 2)) (ha : 0 < H.μ.p a)
    (huw : u ≤ w) (hwv : w ≤ v) (hij : (H.frame X w a).d i j ≤ D)
    (hi : ∀ t, u ≤ t → t < v → H.clock s D r X i t a = 0)
    (hj : ∀ t, u ≤ t → t < v → H.clock s D r X j t a = 0) :
    |(H.frame X v a).b i j - (H.frame X u a).b i j| ≤ r * D := by
  obtain ⟨A, hA⟩ := H.interval_control X ha hr hi
  obtain ⟨B, hB⟩ := H.interval_control X ha hr hj
  have huv := huw.trans hwv
  exact Frame.pathwise_excess hD hr hr₁ hs hn hij
    (hA u le_rfl huv) (hA w huw hwv) (hA v huv le_rfl)
    (hB u le_rfl huv) (hB w huw hwv) (hB v huv le_rfl)

/-- The actual integer count, including every label that ticked at the
same transition. -/
def tickCount (s : ℕ) (D r : ℝ) (X : ι → Ω → Bool) (N : ℕ) (a : Ω) : ℕ :=
  ∑ i, ((range N).filter (fun t => H.clock s D r X i t a = 1)).card

theorem tickCount_eq (s : ℕ) (D r : ℝ) (X : ι → Ω → Bool) (N : ℕ) (a : Ω) :
    (H.tickCount s D r X N a : ℝ) = ∑ i, ∑ t ∈ range N, H.clock s D r X i t a := by
  rw [tickCount, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ t ∈ range N, if H.clock s D r X i t a = 1 then (1 : ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      refine sum_congr rfl fun t _ => ?_
      rcases H.clock_binary s D r X i t a with h | h <;> simp [h]

theorem avg_tickCount (s : ℕ) (D r : ℝ) (X : ι → Ω → Bool) (N : ℕ) :
    avg H.μ (fun a => (H.tickCount s D r X N a : ℝ)) =
      ∑ i, ∑ t ∈ range N, avg H.μ (H.clock s D r X i t) := by
  simp only [avg, H.tickCount_eq, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- The expected total number of ticks on all labels, uniformly in the
horizon and in the adaptive choice of observations. -/
theorem expected_clocks (s : ℕ) (X : ι → Ω → Bool) (N : ℕ) {D r : ℝ}
    (hD : 0 < D) (hr : 0 < r) :
    avg H.μ (fun a => (H.tickCount s D r X N a : ℝ)) ≤
      (Fintype.card ι : ℝ) * Real.log (Fintype.card ι) / Frame.threshold s r := by
  rw [H.avg_tickCount, le_div_iff₀ (Frame.threshold_pos s hr), mul_comm, mul_sum]
  calc
    _ ≤ ∑ _i : ι, Real.log (Fintype.card ι) := by
      refine sum_le_sum fun i _ => ?_
      exact H.expected (Frame.plusField X D i) (Frame.minusField X D i) s
        (Frame.threshold s r) N hD i
        (Frame.plusField_lower X D i) (Frame.minusField_lower X D i)
        (Frame.plusField_self X D i) (Frame.minusField_self X D i)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- Any finite family of positive scales, including the dyadic scales,
costs at most its cardinality times the single-scale estimate. -/
theorem expected_scales (s : ℕ) (X : ι → Ω → Bool) (N : ℕ) {r : ℝ} (hr : 0 < r)
    (scales : Finset ℝ) (hD : ∀ D ∈ scales, 0 < D) :
    avg H.μ (fun a => ((∑ D ∈ scales, H.tickCount s D r X N a : ℕ) : ℝ)) ≤
      (scales.card : ℝ) *
        ((Fintype.card ι : ℝ) * Real.log (Fintype.card ι) / Frame.threshold s r) := by
  simp only [Nat.cast_sum, avg, mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun D h => H.expected_clocks s X N (hD D h) hr).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]

/-! ## An explicit subpolynomial factor -/

/-- The least positive integer `s` with `m ≤ 2 ^ (s ^ 2)`. -/
def clockExponent (m : ℕ) := (Nat.log 2 (m - 1)).sqrt + 1

theorem clockExponent_pos (m : ℕ) : 1 ≤ clockExponent m := Nat.succ_pos _

theorem clockExponent_suffices (m : ℕ) : m ≤ 2 ^ (clockExponent m ^ 2) := by
  have h : m - 1 < 2 ^ (clockExponent m ^ 2) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m - 1)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_sqrt' _))
  omega

theorem clockExponent_minimal {m : ℕ} (hm : 2 ≤ m) :
    2 ^ ((clockExponent m - 1) ^ 2) < m := by
  rw [clockExponent, Nat.add_sub_cancel]
  have h := Nat.pow_log_le_self 2 (x := m - 1) (by omega)
  exact ((Nat.pow_le_pow_right (by decide) (Nat.sqrt_le' _)).trans h).trans_lt (by omega)

/-- A single factor absorbs the logarithm and the inverse threshold apart
from the squared precision parameter. -/
def clockFactor (m : ℕ) := 2 ^ (38 * clockExponent m)

/-- Every fixed power of the overhead is eventually smaller than the
label count. This gives a finite cutoff for the subpolynomial estimate. -/
theorem clockFactor_small (k m : ℕ) (hm : 2 ^ ((38 * k + 1) ^ 2) < m) :
    clockFactor m ^ k < m := by
  have hm₂ : 2 ≤ m := (Nat.one_le_pow _ _ (by decide)).trans_lt hm
  have hs : 38 * k + 1 < clockExponent m := by
    by_contra! hn
    exact hm.not_ge ((clockExponent_suffices m).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hn 2)))
  have he : 38 * clockExponent m * k ≤ (clockExponent m - 1) ^ 2 := by
    generalize clockExponent m = s at hs ⊢
    cases s with
    | zero => omega
    | succ t =>
      rw [Nat.succ_sub_one]
      have h := Nat.mul_le_mul_right (t + 1) (show 38 * k + 2 ≤ t + 1 by omega)
      nlinarith only [h]
  rw [clockFactor, ← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) he).trans_lt (clockExponent_minimal hm₂)

private theorem log_bound {m s : ℕ} (hm : m ≤ 2 ^ (s ^ 2)) :
    Real.log (m : ℝ) ≤ 2 ^ (2 * s) := by
  rcases Nat.eq_zero_or_pos m with rfl | hp
  · rw [Nat.cast_zero, Real.log_zero]
    positivity
  calc
    _ ≤ Real.log ((2 : ℝ) ^ (s ^ 2)) :=
      Real.log_le_log (Nat.cast_pos.mpr hp) (by exact_mod_cast hm)
    _ = (s : ℝ) ^ 2 * Real.log 2 := by rw [Real.log_pow, Nat.cast_pow]
    _ ≤ (s : ℝ) ^ 2 := mul_le_of_le_one_right (sq_nonneg _)
      (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
    _ ≤ 2 ^ (2 * s) := by
      rw [Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg s)
        (by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le) _

private theorem tolerance_denominator {s : ℕ} (hs : 1 ≤ s) :
    (100 : ℝ) * (1 + 2 ^ (s + 1)) ≤ 2 ^ (10 * s) := by
  have h : (1 : ℝ) ≤ 2 ^ (s + 1) := one_le_pow₀ (by norm_num)
  calc
    _ ≤ 2 ^ 7 * (2 ^ (s + 1) + 2 ^ (s + 1)) :=
      mul_le_mul (by norm_num) (add_le_add_left h _) (by positivity) (by positivity)
    _ = 2 ^ (7 + ((s + 1) + 1)) := by
      rw [pow_add (2 : ℝ) 7, pow_succ (2 : ℝ) (s + 1)]
      ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

theorem clock_budget (m : ℕ) (r : ℝ) :
    (m : ℝ) * Real.log m / Frame.threshold (clockExponent m) r ≤
      (m : ℝ) * clockFactor m / r ^ 2 := by
  let s := clockExponent m
  have hfactor : (2 : ℝ) ^ (2 * s) * (2 ^ (10 * s)) ^ 2 * 2 ^ (16 * s) =
      (clockFactor m : ℝ) := by
    rw [clockFactor, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add, ← pow_add]
    exact congrArg ((2 : ℝ) ^ ·) (show 2 * s + 10 * s * 2 + 16 * s = 38 * s by omega)
  calc
    _ = (m : ℝ) * (Real.log m * (100 * (1 + 2 ^ (s + 1))) ^ 2 * 2 ^ (16 * s)) /
        r ^ 2 := by
      rw [Frame.threshold, Frame.tolerance, div_pow, div_div_eq_mul_div, div_div_eq_mul_div]
      unfold s
      ring
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m))
        (sq_nonneg _)
      rw [← hfactor]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (log_bound (clockExponent_suffices m))
        (pow_le_pow_left₀ (by positivity) (tolerance_denominator (clockExponent_pos m)) 2)
        (sq_nonneg _) (by positivity)) (by positivity)

/-- The chosen clocks simultaneously obey the count and movement estimates.
The count has the explicit overhead bounded in `clockFactor_small`. -/
theorem clocks (X : ι → Ω → Bool) (N : ℕ) {D r : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hr₁ : r ≤ 1) :
    let m := Fintype.card ι
    let s := clockExponent m
    avg H.μ (fun a => (H.tickCount s D r X N a : ℝ)) ≤
      (m : ℝ) * clockFactor m / r ^ 2 ∧
    ∀ a, 0 < H.μ.p a → ∀ i j u w v, u ≤ w → w ≤ v → (H.frame X w a).d i j ≤ D →
      (∀ t, u ≤ t → t < v → H.clock s D r X i t a = 0) →
      (∀ t, u ≤ t → t < v → H.clock s D r X j t a = 0) →
      |(H.frame X v a).b i j - (H.frame X u a).b i j| ≤ r * D := by
  intro m s
  refine ⟨(H.expected_clocks s X N hD hr).trans (clock_budget m r), ?_⟩
  intro a ha i j u w v huw hwv hij hi hj
  exact H.pathwise X hD hr hr₁ (clockExponent_pos m) (clockExponent_suffices m)
    ha huw hwv hij hi hj

end

end SFM.Ticks.History
