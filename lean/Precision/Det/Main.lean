module

public import Precision.Det.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# From the two scalar estimates to a binary determinant bound

Weighted sums over ones let us keep row and column calculations
separate. The only spectral input is an inequality for matrices whose
transpose has Euclidean operator norm at most r. The entrywise input
is the sign of the residual P. The theorem `assemble` keeps the whole
sum of residuals. Its spectral hypothesis and the sign of the residuals
are proved in the companion files.
-/

@[expose] public section
namespace Precision.Det
open Finset
open scoped Matrix
noncomputable section

variable {ι : Type} [Fintype ι]

def Binary (A : Matrix ι ι ℝ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

def valence (A : Matrix ι ι ℝ) (i : ι) : ℕ :=
  (univ.filter fun j => A i j = 1).card

def ones (A : Matrix ι ι ℝ) : ℕ := ∑ i, valence A i

def degree (A : Matrix ι ι ℝ) (i : ι) : ℝ := ∑ j, A i j

def invDegree (A : Matrix ι ι ℝ) (r : ℝ) (i : ι) : ℝ := r / degree A i

def total (A : Matrix ι ι ℝ) (f : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * f i j

variable {A M : Matrix ι ι ℝ} {r : ℝ}

omit [Fintype ι] in
theorem Binary.transpose (ha : Binary A) : Binary Aᵀ := fun i j => ha j i

omit [Fintype ι] in
theorem Binary.nonneg (ha : Binary A) (i j : ι) : 0 ≤ A i j := by
  rcases ha i j with h | h <;> simp [h]

theorem Binary.degree_eq (ha : Binary A) (i : ι) : degree A i = (valence A i : ℝ) := by
  unfold degree valence
  have hs : ∑ j, A i j = ∑ j, if A i j = 1 then (1 : ℝ) else 0 := by
    refine sum_congr rfl fun j _ => ?_
    rcases ha i j with h | h <;> simp [h]
  rw [hs, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem Binary.sum_entries (ha : Binary A) : ∑ i, ∑ j, A i j = (ones A : ℝ) := by
  unfold ones
  rw [Nat.cast_sum]
  exact sum_congr rfl fun i _ => ha.degree_eq i

section Totals

variable (A) (f g : ι → ι → ℝ) (c : ℝ)

theorem total_add :
    total A (fun i j => f i j + g i j) = total A f + total A g := by
  simp only [total, mul_add, sum_add_distrib]

theorem total_sub :
    total A (fun i j => f i j - g i j) = total A f - total A g := by
  simp only [total, mul_sub, sum_sub_distrib]

theorem total_mul :
    total A (fun i j => c * f i j) = c * total A f := by
  simp only [total, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem total_transpose :
    total Aᵀ f = total A (fun i j => f j i) := by
  unfold total
  rw [sum_comm]
  rfl

theorem total_row (z : ι → ℝ) :
    total A (fun i _ => z i) = ∑ i, degree A i * z i := by
  simp only [total, degree, sum_mul]

theorem total_col (z : ι → ℝ) :
    total A (fun _ j => z j) = ∑ j, degree Aᵀ j * z j := by
  have e := total_row Aᵀ z
  rwa [total_transpose] at e

end Totals

theorem total_const (ha : Binary A) (c : ℝ) :
    total A (fun _ _ => c) = (ones A : ℝ) * c := by
  simp only [total, ← sum_mul, ha.sum_entries]

theorem total_mono (ha : Binary A) {f g : ι → ι → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    total A f ≤ total A g := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (h i j) (ha.nonneg i j)

theorem total_nonpos (ha : Binary A) {f : ι → ι → ℝ} (h : ∀ i j, f i j ≤ 0) :
    total A f ≤ 0 := by
  refine sum_nonpos fun i _ => sum_nonpos fun j _ => ?_
  exact mul_nonpos_of_nonneg_of_nonpos (ha.nonneg i j) (h i j)

theorem total_degree {x : ι → ℝ} (hx : ∀ i, degree A i * x i = r) (p : ι → ℝ) :
    total A (fun i _ => x i * p i) = r * ∑ i, p i := by
  rw [total_row, mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_assoc, hx]

theorem total_degree_col {y : ι → ℝ} (hy : ∀ j, degree Aᵀ j * y j = r) (p : ι → ℝ) :
    total A (fun _ j => y j * p j) = r * ∑ j, p j := by
  have e := total_degree hy p
  rwa [total_transpose] at e

theorem total_inverse {x : ι → ℝ} (hx : ∀ i, degree A i * x i = r) :
    total A (fun i _ => x i) = (Fintype.card ι : ℝ) * r := by
  rw [total_row]
  simp only [hx, sum_const, card_univ, nsmul_eq_mul]

theorem total_inverse_col {y : ι → ℝ} (hy : ∀ j, degree Aᵀ j * y j = r) :
    total A (fun _ j => y j) = (Fintype.card ι : ℝ) * r := by
  have e := total_inverse hy
  rwa [total_transpose] at e

/-! ## Scaling the determinant -/

def scaled (A : Matrix ι ι ℝ) (a b : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Real.sqrt (a i) * (Real.sqrt (b j) * A i j)

omit [Fintype ι] in
theorem scaled_nonneg (ha : Binary A) (a b : ι → ℝ) (i j : ι) :
    0 ≤ scaled A a b i j :=
  mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (ha.nonneg i j))

omit [Fintype ι] in
theorem scaled_sq (ha : Binary A) {a b : ι → ℝ}
    (hp : ∀ i, 0 < a i) (hq : ∀ j, 0 < b j) (i j : ι) :
    scaled A a b i j ^ 2 = A i j * (a i * b j) := by
  simp only [scaled, Matrix.of_apply, mul_pow, Real.sq_sqrt (hp i).le,
    Real.sq_sqrt (hq j).le]
  rcases ha i j with e | e <;> simp [e]

section Determinant

variable [DecidableEq ι]

theorem degree_pos (ha : Binary A) (hne : A.det ≠ 0) (i : ι) : 0 < degree A i := by
  have h : ∃ j, A i j ≠ 0 := by
    by_contra! hn
    exact hne (Matrix.det_eq_zero_of_row_eq_zero i hn)
  obtain ⟨j, hj⟩ := h
  exact sum_pos' (fun k _ => ha.nonneg i k) ⟨j, mem_univ j, (ha.nonneg i j).lt_of_ne hj.symm⟩

theorem inverse_pos (ha : Binary A) (hne : A.det ≠ 0) (hr : 3 ≤ r) (i : ι) :
    0 < invDegree A r i :=
  div_pos (by linarith) (degree_pos ha hne i)

theorem degree_inv (ha : Binary A) (hne : A.det ≠ 0) (r : ℝ) (i : ι) :
    degree A i * invDegree A r i = r := by
  unfold invDegree
  exact mul_div_cancel₀ _ (degree_pos ha hne i).ne'

theorem scaled_det (A : Matrix ι ι ℝ) (a b : ι → ℝ) :
    (scaled A a b).det =
      (∏ i, Real.sqrt (a i)) * ((∏ j, Real.sqrt (b j)) * A.det) := by
  rw [← Matrix.det_mul_row (fun j => Real.sqrt (b j)) A,
    ← Matrix.det_mul_column (fun i => Real.sqrt (a i))]
  rfl

theorem scaled_det_ne (hne : A.det ≠ 0) {a b : ι → ℝ}
    (hp : ∀ i, 0 < a i) (hq : ∀ j, 0 < b j) : (scaled A a b).det ≠ 0 := by
  rw [scaled_det]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => (Real.sqrt_pos.mpr (hp i)).ne')
    (mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => (Real.sqrt_pos.mpr (hq j)).ne') hne)

omit [DecidableEq ι] in
theorem log_sqrt_prod {a : ι → ℝ} (hp : ∀ i, 0 < a i) :
    2 * Real.log (∏ i, Real.sqrt (a i)) = ∑ i, Real.log (a i) := by
  rw [Real.log_prod (fun i _ => (Real.sqrt_pos.mpr (hp i)).ne'), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.log_sqrt (hp i).le]
  ring

theorem scaled_log (hne : A.det ≠ 0) {a b : ι → ℝ}
    (hp : ∀ i, 0 < a i) (hq : ∀ j, 0 < b j) :
    2 * Real.log |(scaled A a b).det| = 2 * Real.log |A.det| +
      ((∑ i, Real.log (a i)) + ∑ j, Real.log (b j)) := by
  have hpa : (∏ i, Real.sqrt (a i)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => (Real.sqrt_pos.mpr (hp i)).ne'
  have hpb : (∏ j, Real.sqrt (b j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => (Real.sqrt_pos.mpr (hq j)).ne'
  rw [Real.log_abs, Real.log_abs, scaled_det, Real.log_mul hpa (mul_ne_zero hpb hne),
    Real.log_mul hpb hne]
  linarith only [log_sqrt_prod hp, log_sqrt_prod hq]

end Determinant


/-! ## Bounding the scaled norm -/

theorem capped_degree (ha : Binary A) {x : ι → ℝ}
    (hx : ∀ i, degree A i * x i = r) (i : ι) :
    degree A i * cap r (x i) ≤ r := by
  have hdeg : 0 ≤ degree A i := sum_nonneg fun j _ => ha.nonneg i j
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hdeg).trans (hx i).le

theorem norm_bound (ha : Binary A) (hr : 3 ≤ r) {a b : ι → ℝ}
    (hp : ∀ i, 0 < a i) (hq : ∀ j, 0 < b j)
    (hrow : ∀ i, degree A i * a i ≤ r)
    (hcol : ∀ j, degree Aᵀ j * b j ≤ r)
    (hm : ∀ i j, M i j ^ 2 = A i j * (a i * b j)) (z : ι → ℝ) :
    (∑ j, (∑ i, M i j * z i)^2) ≤ R r * ∑ i, (z i)^2 := by
  have hz (i j : ι) : 0 ≤ A i j * (a i * z i ^ 2) :=
    mul_nonneg (ha.nonneg i j) (mul_nonneg (hp i).le (sq_nonneg _))
  have hc (j : ι) :
      (∑ i, M i j * z i)^2 ≤ r * ∑ i, A i j * (a i * z i^2) := by
    have he : ∑ i, A i j * b j ≤ r := by
      rw [← sum_mul]
      exact hcol j
    apply le_trans _ (mul_le_mul_of_nonneg_right he (sum_nonneg fun i _ => hz i j))
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i _ => mul_nonneg (ha.nonneg i j) (hq j).le
    · exact fun i _ => hz i j
    · intro i _
      rw [mul_pow, hm]
      rcases ha i j with e | e <;> rw [e] <;> apply le_of_eq <;> ring
  calc
    _ ≤ ∑ j, r * ∑ i, A i j * (a i * z i^2) := sum_le_sum fun j _ => hc j
    _ = r * ∑ i, (degree A i * a i) * z i^2 := by
      rw [← mul_sum, sum_comm]
      simp only [degree, ← sum_mul, mul_assoc]
    _ ≤ r * ∑ i, r * z i^2 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
    _ = _ := by rw [← mul_sum, ← mul_assoc, R, sq]

/-! ## The second and fourth moments -/

def rowSq (M : Matrix ι ι ℝ) (i : ι) : ℝ := ∑ j, M i j ^ 2

def energy (M : Matrix ι ι ℝ) : ℝ := ∑ i, rowSq M i

def fourth (M : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ k, (∑ j, M i j * M k j)^2

theorem energy_transpose (M : Matrix ι ι ℝ) : energy Mᵀ = energy M := by
  unfold energy rowSq
  rw [sum_comm]
  rfl

theorem energy_scaled {a b : ι → ℝ}
    (hm : ∀ i j, M i j ^ 2 = A i j * (a i * b j)) :
    energy M = total A (fun i j => a i * b j) := by
  simp only [energy, rowSq, hm, total]

theorem fourth_entries (ha : Binary A) {a b : ι → ℝ}
    (hm : ∀ i j, M i j ^ 2 = A i j * (a i * b j)) :
    ∑ i, ∑ j, M i j ^ 4 = total A (fun i j => a i ^ 2 * b j ^ 2) := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change M i j ^ 4 = A i j * (a i ^ 2 * b j ^ 2)
  rw [show M i j ^ 4 = (M i j ^ 2)^2 by ring, hm]
  rcases ha i j with e | e <;> simp [e, mul_pow]

/-- Only nonnegative products at four distinct corners are dropped.
Keeping the diagonal separately avoids counting a single entry twice. -/
theorem fourth_lower (hm : ∀ i j, 0 ≤ M i j) :
    (∑ i, rowSq M i ^ 2) + (∑ j, rowSq Mᵀ j ^ 2) -
      (∑ i, ∑ j, M i j ^ 4) ≤ fourth M := by
  classical
  have hrow (i : ι) :
      (∑ k, ∑ j, M i j ^ 2 * M k j ^ 2) + (rowSq M i ^ 2 - ∑ j, M i j ^ 4) ≤
        ∑ k, (∑ j, M i j * M k j)^2 := by
    have hpair (k : ι) :
        (∑ j, M i j ^ 2 * M k j ^ 2) +
          (if i = k then rowSq M i ^ 2 - ∑ j, M i j ^ 4 else 0) ≤
        (∑ j, M i j * M k j)^2 := by
      by_cases h : i = k
      · subst k
        have h4 : ∑ j, M i j^2 * M i j^2 = ∑ j, M i j^4 :=
          sum_congr rfl fun _ _ => by ring
        rw [ite_eq_left rfl, h4]
        simp only [rowSq, sq]
        linarith
      · rw [ite_eq_right h, add_zero]
        have hs := sum_sq_le_sq_sum_of_nonneg
          (s := univ) (f := fun j => M i j * M k j)
          (fun j _ => mul_nonneg (hm i j) (hm k j))
        simpa only [mul_pow] using hs
    have hs := sum_le_sum (s := univ) fun k _ => hpair k
    rwa [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ i)] at hs
  have hcol : (∑ i, ∑ k, ∑ j, M i j ^ 2 * M k j ^ 2) = ∑ j, rowSq Mᵀ j ^ 2 := by
    calc
      _ = ∑ i, ∑ j, M i j ^ 2 * rowSq Mᵀ j := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        simp only [rowSq, Matrix.transpose_apply, mul_sum]
      _ = _ := by
        rw [sum_comm]
        simp only [← sum_mul, rowSq, Matrix.transpose_apply, sq]
  have hs := sum_le_sum (s := univ) fun i _ => hrow i
  rw [sum_add_distrib, sum_sub_distrib, hcol] at hs
  unfold fourth
  linarith only [hs]


/-! ## Tangents to the diagonal terms -/

/-- Linearization at r θ (aᵢ − 1) is valid even when the multiplier aᵢ
has been capped. The uncapped xᵢ enters only through dᵢ xᵢ = r. -/
theorem row_tangent {x a b : ι → ℝ}
    (hx : ∀ i, degree A i * x i = r)
    (hm : ∀ i j, M i j ^ 2 = A i j * (a i * b j)) :
    2*r * energy M - (Fintype.card ι : ℝ) * r^2 +
      r * total A (fun i j => tangent (a i) (b j) (x i)) ≤
    ∑ i, rowSq M i ^ 2 := by
  have each (i : ι) :
      2*r * rowSq M i - r^2 + r * (∑ j, A i j * tangent (a i) (b j) (x i)) ≤
        rowSq M i ^ 2 := by
    have he : ∑ j, A i j * x i = r := by rw [← sum_mul]; exact hx i
    have hs : ∑ j, A i j * (a i * b j) = rowSq M i :=
      sum_congr rfl fun j _ => (hm i j).symm
    have ht : ∑ j, A i j * tangent (a i) (b j) (x i) =
        2*theta*(a i-1) * (rowSq M i - r) - r * (theta^2*(a i-1)^2) := by
      calc
        _ = ∑ j, (2*theta*(a i-1) * (A i j * (a i * b j) - A i j * x i) -
            (A i j * x i) * (theta^2*(a i-1)^2)) := by
          refine sum_congr rfl fun j _ => ?_
          unfold tangent
          ring
        _ = _ := by
          rw [sum_sub_distrib, ← mul_sum, ← sum_mul, sum_sub_distrib, he, hs]
    rw [ht]
    linarith only [sq_nonneg (rowSq M i - r - r*theta*(a i-1))]
  have hs := sum_le_sum (s := univ) fun i _ => each i
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul] at hs
  exact hs

def penalty (A : Matrix ι ι ℝ) (a b x y : ι → ℝ) : ℝ :=
  total A (fun i j => tangent (a i) (b j) (x i) + tangent (b j) (a i) (y j))

theorem fourth_tangent (ha : Binary A) {x y a b : ι → ℝ}
    (hx : ∀ i, degree A i * x i = r) (hy : ∀ j, degree Aᵀ j * y j = r)
    (hn : ∀ i j, 0 ≤ M i j) (hm : ∀ i j, M i j ^ 2 = A i j * (a i * b j)) :
    4*r * energy M - 2*(Fintype.card ι : ℝ) * r^2 -
      total A (fun i j => a i^2 * b j^2) + r * penalty A a b x y ≤ fourth M := by
  have ht (j i : ι) : Mᵀ j i ^ 2 = Aᵀ j i * (b j * a i) := by
    rw [Matrix.transpose_apply, Matrix.transpose_apply, hm, mul_comm (a i)]
  have hrow := row_tangent hx hm
  have hcol := row_tangent hy ht
  rw [energy_transpose, total_transpose] at hcol
  have h₄ := fourth_lower hn
  rw [fourth_entries ha hm] at h₄
  unfold penalty
  rw [total_add]
  linarith only [hrow, hcol, h₄]

/-! ## Summing the scalar residual -/

theorem sum_residual (ha : Binary A) {x y : ι → ℝ}
    (hx : ∀ i, degree A i * x i = r) (hy : ∀ j, degree Aᵀ j * y j = r) :
    let a := fun i => cap r (x i)
    let b := fun j => cap r (y j)
    B r * total A (fun i j => a i * b j) + C r * total A (fun i j => a i^2 * b j^2)
      - r * ((∑ i, Real.log (a i)) + ∑ j, Real.log (b j))
      - r * C r * penalty A a b x y =
    (B r + C r + 2*u r) * (ones A : ℝ) - 2*u r*(Fintype.card ι : ℝ)*r +
      total A (fun i j => P r (x i) (y j)) := by
  dsimp only [P]
  rw [total_sub, total_add, total_sub, total_sub, total_sub, total_sub, total_add,
    total_mul, total_mul, total_degree hx, total_degree_col hy, total_const ha,
    total_const ha, total_mul, total_sub, total_add, total_inverse hx, total_inverse_col hy,
    total_const ha, total_mul]
  unfold penalty
  ring


/-! ## Algebra of the supporting line -/

theorem B_identity (hr : 3 ≤ r) : B r = r * (h₁ r - 4*r*gamma r) := by
  have ht : 0 < r-1 := by linarith
  unfold B u C h₁ R t
  field_simp
  ring

theorem slope_identity (hr : 3 ≤ r) : B r + C r + 2*u r = 2*r*alpha r := by
  have hr0 : 0 < r := by linarith
  unfold alpha B
  field_simp
  ring

theorem projective_identity (hr : 3 ≤ r) :
    h₀ r + 2 * gamma r * R r + B r + C r =
      ((v r - 1)*Real.log (t r) + Real.log (R r)) / v r := by
  have step : h₀ r + 2 * gamma r * R r + B r + C r =
      Real.log (t r) + 1 / t r - gamma r * v r := by
    unfold h₀ B u C v R t
    ring
  have hg : gamma r * v r ^ 2 = R r / t r - 1 - (Real.log (R r) - Real.log (t r)) := by
    rw [gamma, div_mul_cancel₀ _ (pow_pos (v_pos hr) 2).ne',
      Real.log_div (R_pos hr).ne' (t_pos hr).ne']
  have hv : 1 / t r * v r = R r / t r - 1 := by
    rw [v, mul_sub, div_mul_cancel₀ _ (t_pos hr).ne']
    ring
  rw [step, eq_div_iff (v_pos hr).ne']
  linarith only [hg, hv]

/-- The projective-plane value and the correction for the actual density. -/
def bound (r n e : ℝ) : ℝ :=
  n / (2 * v r) * ((v r - 1)*Real.log (t r) + Real.log (R r)) + alpha r * (e-r*n)

theorem bound_identity (hr : 3 ≤ r) (n e : ℝ) :
    n*r*(h₀ r + 2*gamma r*R r) + (B r + C r + 2*u r)*e - 2*u r*n*r =
      2*r * bound r n e := by
  calc
    _ = n*r*(h₀ r + 2*gamma r*R r + B r + C r) +
        (B r + C r + 2*u r)*(e-r*n) := by ring
    _ = _ := by
      rw [projective_identity hr, slope_identity hr]
      unfold bound
      have hv := v_pos hr
      field_simp

/-- Isolate the algebra from the matrix identities. Keeping the sum p
of the entrywise residuals gives a quantitative version of the bound. -/
theorem combine (hr : 3 ≤ r) {n e d m s f g q w p : ℝ}
    (hd : 2*m = 2*d + s)
    (hs : 2*m ≤ n*h₀ r + h₁ r*f - gamma r*g)
    (hg : 4*r*f - 2*n*r^2 - q + r*w ≤ g)
    (hp : B r*f + C r*q - r*s - r*C r*w =
      (B r + C r + 2*u r)*e - 2*u r*n*r + p) :
    d ≤ bound r n e + p/(2*r) := by
  have hr0 : 0 < r := by linarith
  have h2 : 0 < 2*r := by positivity
  rw [hd] at hs
  have hs' := mul_le_mul_of_nonneg_left hs hr0.le
  have hg' := mul_le_mul_of_nonneg_left hg (mul_pos hr0 (gamma_pos hr)).le
  apply le_of_mul_le_mul_left _ h2
  rw [mul_add, mul_div_cancel₀ _ h2.ne', ← bound_identity hr]
  rw [B_identity hr] at hp ⊢
  unfold C at hp ⊢
  unfold R
  linarith only [hs', hg', hp]

/-- The analytic part is independent of the binary matrix until the
entrywise residuals are evaluated. -/
def residual (A : Matrix ι ι ℝ) (r : ℝ) : ℝ :=
  total A (fun i j => P r (invDegree A r i) (invDegree Aᵀ r j))

/-- The sharp determinant estimate before bounding the scalar residual. -/
theorem assemble [DecidableEq ι] (ha : Binary A) (hne : A.det ≠ 0) (hr : 3 ≤ r)
    (spectral : ∀ N : Matrix ι ι ℝ, N.det ≠ 0 →
      (∀ z : ι → ℝ, (∑ j, (∑ i, N i j * z i)^2) ≤ R r * ∑ i, (z i)^2) →
      2 * Real.log |N.det| ≤
        (Fintype.card ι : ℝ) * h₀ r + h₁ r * energy N - gamma r * fourth N) :
    Real.log |A.det| ≤ bound r (Fintype.card ι) (ones A) + residual A r / (2*r) := by
  have hne' : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  let x := invDegree A r
  let y := invDegree Aᵀ r
  let a := fun i => cap r (x i)
  let b := fun j => cap r (y j)
  let N := scaled A a b
  have hx : ∀ i, degree A i * x i = r := degree_inv ha hne r
  have hy : ∀ j, degree Aᵀ j * y j = r := degree_inv ha.transpose hne' r
  have hp (i : ι) : 0 < a i := cap_pos hr (inverse_pos ha hne hr i)
  have hq (j : ι) : 0 < b j := cap_pos hr (inverse_pos ha.transpose hne' hr j)
  have hm : ∀ i j, N i j^2 = A i j * (a i * b j) := scaled_sq ha hp hq
  have hb := norm_bound ha hr hp hq (capped_degree ha hx) (capped_degree ha.transpose hy) hm
  have hs := spectral N (scaled_det_ne hne hp hq) hb
  have hg := fourth_tangent ha hx hy (scaled_nonneg ha a b) hm
  refine combine hr (scaled_log hne hp hq) hs hg ?_
  rw [energy_scaled hm]
  exact sum_residual ha hx hy

end
end Precision.Det
