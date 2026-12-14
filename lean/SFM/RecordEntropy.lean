module

public import SFM.Movement

/-!
# Fixed-law estimates for growing latent records

An observation changes the law while keeping every record fixed.
An insertion changes the records while keeping the law fixed.
The two operations can therefore be charged separately. Projection only
needs to recover the old record on states of positive old weight.
-/

@[expose] public section

namespace SFM.RecordEntropy

open Finset Real Movement Resample
open scoped Classical

noncomputable section

variable {Ω Y Z T : Type*} [Fintype Ω] {p q : Ω → ℝ}

private theorem atom_le (r : Ω → Y) (hp : ∀ a, 0 ≤ p a) (a : Ω) :
    p a ≤ lawOf r p (r a) := by
  have h := single_le_sum (f := fun b => p b * flag (fun i => r i = r a) b)
    (fun b _ => mul_nonneg (hp b) (show 0 ≤ flag _ b by unfold flag; split <;> simp))
    (mem_univ a)
  simpa [lawOf, prob, flag] using h

private theorem law_ac (r : Ω → Y) (hp : ∀ a, 0 ≤ p a)
    (hac : ∀ a, p a = 0 → q a = 0) (y : Y) :
    lawOf r p y = 0 → lawOf r q y = 0 := by
  intro h
  apply sum_eq_zero
  intro a _
  by_cases ha : r a = y
  · subst y
    rw [hac a (le_antisymm ((atom_le r hp a).trans_eq h) (hp a)), zero_mul]
  · simp [flag, ha]

variable [Fintype Y]

/-- A finite-record entropy charge between two input laws. The scalar
divergence includes the linear terms, so zero rows are allowed. -/
def charge (r : Ω → Y) (p q : Ω → ℝ) : ℝ :=
  ∑ y, divergence (lawOf r p y) (lawOf r q y)

theorem charge_nonneg (r : Ω → Y) (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ a, 0 ≤ q a) (hac : ∀ a, p a = 0 → q a = 0) :
    0 ≤ charge r p q := by
  refine sum_nonneg (fun y _ => ?_)
  exact (sq_nonneg _).trans (hellinger_le (prob_nonneg hp _)
    (prob_nonneg hq _) (law_ac r hp hac y))

/-- Entropy written as an average on the input states. -/
theorem entropy_eq (r : Ω → Y) (p : Ω → ℝ) :
    entropy r p = -∑ a, p a * log (lawOf r p (r a)) := by
  unfold entropy
  congr 1
  simp only [lawOf, prob, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [flag]

theorem entropy_nonneg (r : Ω → Y) (hp : ∀ a, 0 ≤ p a)
    (ht : ∑ a, p a = 1) : 0 ≤ entropy r p := by
  apply neg_nonneg.mpr
  exact sum_nonpos (fun y _ => mul_nonpos_of_nonneg_of_nonpos (prob_nonneg hp _)
    (log_nonpos (prob_nonneg hp _) (prob_le_one hp ht _)))

theorem entropy_const (y : Y) (ht : ∑ a, p a = 1) :
    entropy (fun _ : Ω => y) p = 0 := by
  rw [entropy_eq]
  simp [lawOf, prob, flag, ht]

/-- The weights predicting the record need not sum to one. The linear
part of the divergence pays for any excess mass. -/
theorem entropy_le_weights (r : Ω → Y) (v : Y → ℝ)
    (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1)
    (hv : ∀ y, 0 ≤ v y)
    (hs : ∀ a, 0 < p a → 0 < v (r a)) :
    entropy r p ≤ (∑ y, v y) - 1 - ∑ a, p a * log (v (r a)) := by
  have hzero (y : Y) (hy : v y = 0) : lawOf r p y = 0 := by
    apply sum_eq_zero
    intro a _
    rcases (hp a).eq_or_lt with ha | ha
    · rw [← ha, zero_mul]
    by_cases he : r a = y
    · exact False.elim ((hs a ha).ne' (he ▸ hy))
    · simp [flag, he]
  have hn : 0 ≤ ∑ y, divergence (v y) (lawOf r p y) :=
    sum_nonneg fun y _ => (sq_nonneg _).trans
      (hellinger_le (hv y) (prob_nonneg hp _) (hzero y))
  have he : ∑ y, lawOf r p y * log (v y) = ∑ a, p a * log (v (r a)) := by
    simp only [lawOf, prob, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl (fun a _ => by simp [flag])
  simp only [divergence, sum_add_distrib, sum_sub_distrib, law_total, ht, he] at hn
  unfold entropy
  linarith only [hn]

/-- A predictive distribution on words may charge unreachable words.
It suffices that it gives positive weight to every actual word. -/
theorem entropy_le_code (r : Ω → Y) (v : Y → ℝ)
    (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1)
    (hv : ∀ y, 0 ≤ v y) (hvt : ∑ y, v y = 1)
    (hs : ∀ a, 0 < p a → 0 < v (r a)) :
    entropy r p ≤ -∑ a, p a * log (v (r a)) := by
  simpa only [hvt, sub_self, zero_sub] using entropy_le_weights r v hp ht hv hs

/-- Charge a frequent default word weight one and all exceptions weight δ.
This covers both binary flag changes and ternary signed differences. -/
theorem entropy_rare (r : Ω → Y) (y₀ : Y)
    (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) {δ : ℝ} (hδ : 0 < δ) :
    entropy r p ≤ (Fintype.card Y - 1 : ℝ) * δ +
      prob p (fun a => r a ≠ y₀) * log (1 / δ) := by
  let v := fun y : Y => if y = y₀ then (1 : ℝ) else δ
  have hv (y : Y) : 0 < v y := by
    unfold v
    split
    · exact one_pos
    · exact hδ
  have hvsum : (∑ y, v y) = (Fintype.card Y - 1 : ℝ) * δ + 1 := by
    have he (y : Y) : v y = δ + (if y = y₀ then 1 - δ else 0) := by
      unfold v
      split <;> ring
    simp_rw [he, sum_add_distrib]
    simp only [sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true]
    ring
  have he (a : Ω) : p a * log (v (r a)) = p a * flag (fun b => r b ≠ y₀) a * log δ := by
    by_cases h : r a = y₀ <;> simp [v, h, flag]
  refine (entropy_le_weights r v hp ht (fun y => (hv y).le)
    (fun a _ => hv (r a))).trans_eq ?_
  rw [hvsum, one_div, log_inv, add_sub_cancel_right, mul_neg, ← sub_eq_add_neg, prob, sum_mul]
  exact congrArg (_ - ·) (sum_congr rfl fun a _ => he a)

variable [Fintype Z]

/-- The increase caused by appending a coordinate is at most its
entropy at the current posterior, without any independence hypothesis. -/
theorem entropy_append_le (r : Ω → Y) (e : Ω → Z)
    (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) :
    entropy (fun a => (r a, e a)) p ≤ entropy r p + entropy e p := by
  let v := fun yz : Y × Z => lawOf r p yz.1 * lawOf e p yz.2
  have hv (yz : Y × Z) : 0 ≤ v yz :=
    mul_nonneg (prob_nonneg hp _) (prob_nonneg hp _)
  have hvt : ∑ yz, v yz = 1 := by
    simp only [v, Fintype.sum_prod_type, ← mul_sum, law_total, ht, mul_one]
  have hs (a : Ω) (ha : 0 < p a) : 0 < v (r a, e a) :=
    mul_pos (ha.trans_le (atom_le r hp a)) (ha.trans_le (atom_le e hp a))
  refine (entropy_le_code _ v hp ht hv hvt hs).trans_eq ?_
  rw [entropy_eq, entropy_eq, ← neg_add, ← sum_add_distrib]
  apply congrArg Neg.neg
  refine sum_congr rfl fun a _ => ?_
  rcases (hp a).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_mul, zero_mul, add_zero]
  exact congrArg (p a * ·) (log_mul (ha.trans_le (atom_le r hp a)).ne'
    (ha.trans_le (atom_le e hp a)).ne') |>.trans (mul_add _ _ _)

omit [Fintype Y] in
private theorem law_project (r : Ω → Y) (s : Ω → Z) (π : Z → Y)
    (h : ∀ a, 0 < p a → π (s a) = r a) (hp : ∀ a, 0 ≤ p a) (y : Y) :
    lawOf r p y = ∑ z with π z = y, lawOf s p z := by
  rw [law_event s p _ (fun a => π (s a) = y) (by simp)]
  refine sum_congr rfl (fun a _ => ?_)
  rcases (hp a).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_mul]
  · simp only [flag, h a ha]

/-- Reading a coarser record cannot increase entropy. -/
theorem entropy_mono (r : Ω → Y) (s : Ω → Z) (π : Z → Y)
    (h : ∀ a, 0 < p a → π (s a) = r a) (hp : ∀ a, 0 ≤ p a) :
    entropy r p ≤ entropy s p := by
  rw [entropy_eq, entropy_eq, neg_le_neg_iff]
  refine sum_le_sum fun a _ => ?_
  rcases (hp a).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ ha.le
  apply log_le_log (ha.trans_le (atom_le s hp a))
  rw [law_project r s π h hp]
  exact single_le_sum (f := lawOf s p) (fun _ _ => prob_nonneg hp _)
    (mem_filter.mpr ⟨mem_univ _, h a ha⟩)

/-- A new record may be any deterministic function of the old record
and an extra symbol. For a decreasing flag it suffices to encode the
bit of erasure, since its previous value is already recorded. -/
theorem entropy_recode_le {W : Type*} [Fintype W]
    (r : Ω → Y) (e : Ω → Z) (s : Ω → W) (π : Y × Z → W)
    (h : ∀ a, 0 < p a → π (r a, e a) = s a)
    (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) :
    entropy s p ≤ entropy r p + entropy e p :=
  (entropy_mono s (fun a => (r a, e a)) π h hp).trans (entropy_append_le r e hp ht)

private theorem divergence_line {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x = 0 → y = 0) (hz : 0 < z) :
    y * log z + x * (1 - z) ≤ divergence x y := by
  rcases hx.eq_or_lt with h | h
  · simp [ha h.symm, ← h, divergence]
  have h₀ := (sq_nonneg _).trans (hellinger_le (mul_pos h hz).le hy
    (fun e => False.elim ((mul_pos h hz).ne' e)))
  unfold divergence at *
  rw [log_mul h.ne' hz.ne'] at h₀
  linarith only [h₀]

omit [Fintype Ω] in
/-- Log-sum inequality, including an empty group. -/
theorem divergence_sum_le (s : Finset Ω) (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ a, 0 ≤ q a) (hac : ∀ a, p a = 0 → q a = 0) :
    divergence (∑ a ∈ s, p a) (∑ a ∈ s, q a) ≤
      ∑ a ∈ s, divergence (p a) (q a) := by
  rcases (sum_nonneg (s := s) (fun a _ => hq a)).eq_or_lt with h | h
  · have hz := (sum_eq_zero_iff_of_nonneg (fun a _ => hq a)).mp h.symm
    rw [← h]
    simp only [divergence, zero_mul, sub_self, zero_add]
    exact le_of_eq (sum_congr rfl (fun a ha => by simp [hz a ha]))
  have h₁ : 0 < ∑ a ∈ s, p a := by
    refine lt_of_le_of_ne (sum_nonneg fun a _ => hp a) fun he => h.ne' ?_
    have hz := (sum_eq_zero_iff_of_nonneg (fun a _ => hp a)).mp he.symm
    exact sum_eq_zero (fun a ha => hac a (hz a ha))
  refine le_trans ?_ (sum_le_sum (fun a _ =>
    divergence_line (hp a) (hq a) (hac a) (div_pos h h₁)))
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, log_div h.ne' h₁.ne', mul_sub,
    mul_sub, mul_div_cancel₀ _ h₁.ne']
  exact le_of_eq (by unfold divergence; ring)

/-- A finer fixed record pays at least the charge of a projected one. -/
theorem charge_mono (r : Ω → Y) (s : Ω → Z) (π : Z → Y)
    (h : ∀ a, 0 < p a → π (s a) = r a)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (hac : ∀ a, p a = 0 → q a = 0) :
    charge r p q ≤ charge s p q := by
  have hqπ (a : Ω) (ha : 0 < q a) : π (s a) = r a :=
    h a (lt_of_le_of_ne (hp a) fun he => ha.ne' (hac a he.symm))
  unfold charge
  calc
    _ ≤ ∑ y, ∑ z with π z = y, divergence (lawOf s p z) (lawOf s q z) := by
      refine sum_le_sum fun y _ => ?_
      rw [law_project r s π h hp, law_project r s π hqπ hq]
      exact divergence_sum_le _ (fun _ => prob_nonneg hp _)
        (fun _ => prob_nonneg hq _) (law_ac s hp hac)
    _ = _ := by
      simp_rw [sum_filter]
      rw [sum_comm]
      simp

theorem cost_mono (μ : Law Ω) (τ : Ω → T) (r : Ω → Y) (s : Ω → Z) (π : Z → Y)
    (h : ∀ a, 0 < μ.p a → π (s a) = r a) (a : Ω) :
    cost μ τ r a ≤ cost μ τ s a := by
  refine charge_mono r s π h μ.nonneg (kernel_nonneg μ τ a) ?_
  intro b hb
  simp [kernel, hb]

end

end SFM.RecordEntropy
