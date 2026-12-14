module

public import SFM.TickLoss
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# A clock at a label in a finite history tree

The transcript at the next time refines the current one. Both rows are
posterior means of fixed hidden vectors. At the last restart we remember
the tangent to the log potential. That affine function has the same mean
at the current and the next posterior. A tick switches to a new tangent,
increasing the value by at least the threshold. This proves the expected
count for an arbitrary adaptive history, including truncations.
-/

@[expose] public section
namespace SFM.Ticks
open Finset Real Resample Movement
open scoped Classical
noncomputable section

variable {Ω ι T : Type*} [Fintype Ω]

/-- The public transcript may include earlier query addresses, signs,
recorded randomness and the outcomes of virtual observations. -/
structure History (Ω T : Type*) [Fintype Ω] where
  μ : Law Ω
  info : ℕ → Ω → T
  refines : ∀ t a b, info (t+1) a = info (t+1) b → info t a = info t b

namespace History
variable (H : History Ω T)

/-- Every earlier transcript is determined by the current one. -/
theorem earlier {i j : ℕ} (h : i ≤ j) {a b : Ω} (he : H.info j a = H.info j b) :
    H.info i a = H.info i b := by
  induction h with
  | refl => exact he
  | step h ih => exact ih (H.refines _ _ _ he)

/-- Public coefficients can be pulled past finite conditioning. -/
theorem paired (t : ℕ) (A X : Ω → ℝ)
    (ha : ∀ a b, H.info t a = H.info t b → A a = A b) :
    avg H.μ (fun a => A a * posterior H.μ (H.info t) X a) =
      avg H.μ (fun a => A a * X a) := by
  unfold avg
  rw [← mean_posterior H.μ (H.info t) (fun a => A a * X a)]
  apply sum_congr rfl
  intro a _
  simp only [posterior, mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases he : H.info t b = H.info t a
  · rw [ha b a he]
    ring
  · simp [kernel, he]

def read (P : Ω → ι → ℝ) (t : ℕ) (a : Ω) (i : ι) :=
  posterior H.μ (H.info t) (fun b => P b i) a

theorem read_eq (P : Ω → ι → ℝ) {t j : ℕ} (h : t ≤ j) {a b : Ω}
    (he : H.info j a = H.info j b) : H.read P t a = H.read P t b := by
  funext i
  simp only [read, posterior_eq, mass, H.earlier h he]

variable [Fintype ι] (P Q : Ω → ι → ℝ) (s : ℕ) (τ : ℝ)

def distance (t j : ℕ) (a : Ω) := excess s
  (H.read P t a) (H.read Q t a) (H.read P j a) (H.read Q j a)

/-- The watch restarts exactly when its divergence reaches the threshold. -/
def start : ℕ → Ω → ℕ
  | 0, _ => 0
  | t+1, a =>
    let k := start t a
    if τ ≤ H.distance P Q s k (t+1) a then t+1 else k

theorem start_le (t : ℕ) (a : Ω) : H.start P Q s τ t a ≤ t := by
  induction t with
  | zero => exact le_refl _
  | succ t ih =>
    rw [start]
    split
    · exact le_refl _
    · exact le_trans ih (Nat.le_succ t)

theorem start_eq (t : ℕ) {a b : Ω} (he : H.info t a = H.info t b) :
    H.start P Q s τ t a = H.start P Q s τ t b := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hs := ih (H.refines t a b he)
    have hb := Nat.le.step (H.start_le P Q s τ t b)
    rw [start, start]
    rw [hs, distance, distance, H.read_eq P hb he, H.read_eq Q hb he,
      H.read_eq P (le_refl _) he, H.read_eq Q (le_refl _) he]

def stored (X : Ω → ι → ℝ) (t : ℕ) (a : Ω) :=
  H.read X (H.start P Q s τ t a) a

theorem stored_eq (X : Ω → ι → ℝ) (t : ℕ) {a b : Ω} (he : H.info t a = H.info t b) :
    H.stored P Q s τ X t a = H.stored P Q s τ X t b := by
  rw [stored, stored, H.start_eq P Q s τ t he]
  exact H.read_eq X (H.start_le P Q s τ t b) he

def tick (t : ℕ) (a : Ω) : ℝ :=
  if τ ≤ H.distance P Q s (H.start P Q s τ t a) (t+1) a then 1 else 0

def account (t j : ℕ) (a : Ω) :=
  phi s (H.stored P Q s τ P t a) (H.stored P Q s τ Q t a) -
    tangent s (H.stored P Q s τ P t a) (H.stored P Q s τ Q t a)
      (H.read P j a) (H.read Q j a)

theorem tick_le (t : ℕ) (a : Ω) :
    τ * H.tick P Q s τ t a ≤
    H.account P Q s τ (t+1) (t+1) a - H.account P Q s τ t (t+1) a := by
  let E := τ ≤ H.distance P Q s (H.start P Q s τ t a) (t+1) a
  by_cases he : E
  · unfold E at he
    have hs : H.start P Q s τ (t+1) a = t+1 := by simp only [start, ite_eq_left he]
    rw [tick, ite_eq_left he, mul_one]
    simp only [account, stored, hs]
    unfold distance excess at he
    have h0 : tangent s (H.read P (t+1) a) (H.read Q (t+1) a)
        (H.read P (t+1) a) (H.read Q (t+1) a) = 0 := by simp [tangent]
    rw [h0]
    linarith only [he]
  · unfold E at he
    have hs : H.start P Q s τ (t+1) a = H.start P Q s τ t a := by
      simp only [start, ite_eq_right he]
    simp only [tick, ite_eq_right he, mul_zero, account, stored, hs, sub_self, le_refl]

theorem close_at_start (hτ : 0 < τ) (t : ℕ) (a : Ω) :
    H.distance P Q s (H.start P Q s τ t a) t a < τ := by
  have h0 (j : ℕ) : H.distance P Q s j j a = 0 := by
    simp [distance, excess, tangent]
  cases t with
  | zero => simpa only [start, h0] using hτ
  | succ t =>
    rw [start]
    split
    · simpa only [h0] using hτ
    · rename_i h
      exact lt_of_not_ge h

theorem unchanged {u v : ℕ} {a : Ω} (huv : u ≤ v)
    (hs : ∀ t, u ≤ t → t < v → H.tick P Q s τ t a = 0) :
    H.start P Q s τ v a = H.start P Q s τ u a := by
  induction v, huv using Nat.le_induction with
  | base => rfl
  | succ v hv ih =>
    have hk := hs v hv (Nat.lt_succ_self _)
    rw [start]
    split
    · rename_i h
      simp [tick, h] at hk
    · exact ih fun t ht ht' => hs t ht (Nat.lt_succ_of_lt ht')

/-- One common reference throughout a half-open interval without a tick. -/
theorem silent (hτ : 0 < τ) {u v : ℕ} {a : Ω} (huv : u ≤ v)
    (hs : ∀ t, u ≤ t → t < v → H.tick P Q s τ t a = 0) :
    H.distance P Q s (H.start P Q s τ u a) v a < τ := by
  rw [← H.unchanged P Q s τ huv hs]
  exact H.close_at_start P Q s τ hτ v a

omit [Fintype ι] in
private theorem step_read (t : ℕ) (A : Ω → ℝ) (X : Ω → ι → ℝ) (i : ι)
    (ha : ∀ a b, H.info t a = H.info t b → A a = A b) :
    avg H.μ (fun a => A a * H.read X (t+1) a i) =
      avg H.μ (fun a => A a * H.read X t a i) := by
  unfold read
  rw [H.paired (t+1) A _ (fun a b h => ha a b (H.refines _ _ _ h)), H.paired t A _ ha]

private theorem center_read (t : ℕ) (A : Ω → ℝ) (X : Ω → ι → ℝ) (i : ι)
    (ha : ∀ a b, H.info t a = H.info t b → A a = A b) :
    avg H.μ (fun a => A a *
      ((H.read X (t+1) a i - H.stored P Q s τ X t a i) / H.stored P Q s τ X t a i)) =
    avg H.μ (fun a => A a *
      ((H.read X t a i - H.stored P Q s τ X t a i) / H.stored P Q s τ X t a i)) := by
  let c : Ω → ℝ := fun a => A a / H.stored P Q s τ X t a i
  have hc (a b : Ω) (he : H.info t a = H.info t b) : c a = c b := by
    simp only [c, ha a b he, H.stored_eq P Q s τ X t he]
  have form (j : ℕ) (a : Ω) :
      A a * ((H.read X j a i - H.stored P Q s τ X t a i) / H.stored P Q s τ X t a i) =
      c a * H.read X j a i - c a * H.stored P Q s τ X t a i := by
    unfold c
    ring
  simp only [form, avg_sub, H.step_read t c X i hc]

private theorem sum_avg (g : Ω → ι → ℝ) :
    avg H.μ (fun a => ∑ i, g a i) = ∑ i, avg H.μ (fun a => g a i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

/-- Continuing yesterday's tangent to the next transcript has zero drift. -/
theorem account_mean (t : ℕ) :
    avg H.μ (H.account P Q s τ t (t+1)) = avg H.μ (H.account P Q s τ t t) := by
  unfold account tangent
  rw [avg_sub, avg_sub, avg_scale, avg_scale, H.sum_avg, H.sum_avg]
  congr 2
  apply sum_congr rfl
  intro i _
  let A := fun a => row s (H.stored P Q s τ P t a) (H.stored P Q s τ Q t a) i
  have ha (a b : Ω) (he : H.info t a = H.info t b) : A a = A b := by
    simp only [A, H.stored_eq P Q s τ P t he, H.stored_eq P Q s τ Q t he]
  simp only [mul_add, avg_add]
  exact congrArg₂ (· + ·) (H.center_read P Q s τ t A P i ha)
    (H.center_read P Q s τ t A Q i ha)

/-- Ticks are paid at the moment of a change of tangent. -/
theorem accumulated (N : ℕ) :
    τ * ∑ t ∈ range N, avg H.μ (H.tick P Q s τ t) ≤
      avg H.μ (H.account P Q s τ N N) - avg H.μ (H.account P Q s τ 0 0) := by
  induction N with
  | zero => simp
  | succ t ih =>
    have h := avg_mono H.μ (fun a _ => H.tick_le P Q s τ t a)
    rw [avg_scale, avg_sub, H.account_mean] at h
    rw [sum_range_succ, mul_add]
    linarith only [ih, h]

omit [Fintype ι] in
theorem read_lower (X : Ω → ι → ℝ) {D : ℝ} {a : Ω} (ha : 0 < H.μ.p a)
    (hX : ∀ b k, D ≤ X b k) (t : ℕ) (k : ι) : D ≤ H.read X t a k := by
  have ht := kernel_total H.μ (H.info t) ha
  calc
    _ = ∑ b, kernel H.μ (H.info t) a b * D := by rw [← sum_mul, ht, one_mul]
    _ ≤ _ := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hX b k) (kernel_nonneg _ _ a b)

omit [Fintype ι] in
theorem read_same (X : Ω → ι → ℝ) {D : ℝ} {a : Ω} (ha : 0 < H.μ.p a)
    (i : ι) (hX : ∀ b, X b i = D) (t : ℕ) : H.read X t a i = D := by
  simp only [read, posterior, hX, ← sum_mul, kernel_total H.μ (H.info t) ha, one_mul]

/-- No term of the sum exceeds the self term. -/
theorem range_bound {p q : ι → ℝ} {D : ℝ} (hD : 0 < D) (i : ι)
    (hp : ∀ j, D ≤ p j) (hq : ∀ j, D ≤ q j) (hp0 : p i = D) (hq0 : q i = D) :
    log ((D * D) ^ s)⁻¹ ≤ phi s p q ∧
    phi s p q ≤ log ((D * D) ^ s)⁻¹ + log (Fintype.card ι) := by
  let R := ((D * D) ^ s)⁻¹
  have hR : 0 < R := inv_pos.mpr (pow_pos (mul_pos hD hD) _)
  have hpos (j : ι) : 0 < (p j * q j) ^ s :=
    pow_pos (mul_pos (hD.trans_le (hp j)) (hD.trans_le (hq j))) _
  have hl : R ≤ ∑ j, ((p j * q j) ^ s)⁻¹ := by
    have ht := single_le_sum (s := univ) (f := fun j => ((p j * q j) ^ s)⁻¹)
      (fun j _ => (inv_pos.mpr (hpos j)).le) (mem_univ i)
    simpa only [hp0, hq0] using ht
  have hu : ∑ j, ((p j * q j) ^ s)⁻¹ ≤ R * (Fintype.card ι : ℝ) := by
    calc
      _ ≤ ∑ _j : ι, R := by
        refine sum_le_sum fun j _ => ?_
        unfold R
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le (pow_pos (mul_pos hD hD) _)
          (pow_le_pow_left₀ (mul_pos hD hD).le
            (mul_le_mul (hp j) (hq j) hD.le (hD.trans_le (hp j)).le) _)
      _ = _ := by simp [mul_comm]
  have : Nonempty ι := ⟨i⟩
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  exact ⟨log_le_log hR hl, (log_le_log (hR.trans_le hl) hu).trans_eq (log_mul hR.ne' hn.ne')⟩

/-- A bound uniform in the horizon and in the history-generating policy.
Only the coordinates at time zero and at the horizon enter the range bound. -/
theorem expected (N : ℕ) {D : ℝ} (hD : 0 < D) (i : ι)
    (hp : ∀ a k, D ≤ P a k) (hq : ∀ a k, D ≤ Q a k)
    (hp0 : ∀ a, P a i = D) (hq0 : ∀ a, Q a i = D) :
    τ * ∑ t ∈ range N, avg H.μ (H.tick P Q s τ t) ≤ log (Fintype.card ι) := by
  have : Nonempty ι := ⟨i⟩
  let R := log ((D * D) ^ s)⁻¹
  have hlo : R ≤ avg H.μ (H.account P Q s τ 0 0) := by
    rw [← avg_const H.μ R]
    apply avg_mono H.μ
    intro a ha
    simp only [account, stored, start, tangent, sub_self, zero_div, add_zero, mul_zero,
      sum_const_zero, sub_zero]
    exact (range_bound s hD i (H.read_lower P ha hp 0) (H.read_lower Q ha hq 0)
      (H.read_same P ha i hp0 0) (H.read_same Q ha i hq0 0)).1
  have hhi : avg H.μ (H.account P Q s τ N N) ≤ R + log (Fintype.card ι) := by
    rw [← avg_const H.μ (R + log (Fintype.card ι))]
    apply avg_mono H.μ
    intro a ha
    have he := excess_nonneg s
      (p := H.stored P Q s τ P N a) (q := H.stored P Q s τ Q N a)
      (u := H.read P N a) (v := H.read Q N a)
      (fun k => hD.trans_le (H.read_lower P ha hp _ k))
      (fun k => hD.trans_le (H.read_lower Q ha hq _ k))
      (fun k => hD.trans_le (H.read_lower P ha hp N k))
      (fun k => hD.trans_le (H.read_lower Q ha hq N k))
    refine le_trans ?_ (range_bound s hD i (H.read_lower P ha hp N)
      (H.read_lower Q ha hq N) (H.read_same P ha i hp0 N) (H.read_same Q ha i hq0 N)).2
    unfold account
    unfold excess at he
    linarith only [he]
  linarith only [hlo, hhi, H.accumulated P Q s τ N]

end History
end
end SFM.Ticks
