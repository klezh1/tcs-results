module

public import SFM.TickLoss

/-!
# A common witness for two clocks

Each neighbor contributes a single weight formed from the product of its
two signed coordinates. At the time of contact the weights of the two
labels are comparable. The self term bounds the mass of distant neighbors.
Removing those neighbors and both exceptional sets leaves one witness for
the two labels, even when their clock intervals started at different times.
-/

@[expose] public section

namespace SFM.Ticks

open Finset

noncomputable section

variable {ι : Type*}

/-- Disagreement distances and signed contrasts at one observation. -/
structure Frame (ι : Type*) where
  d : ι → ι → ℝ
  b : ι → ι → ℝ
  diag : ∀ i, d i i = 0
  triangle : ∀ i j k, |d i k - d j k| ≤ d i j
  bound : ∀ i j, |b i j| ≤ d i j
  subtract : ∀ i j k, b i k - b j k = b i j

namespace Frame

section Bits

open Movement

variable {Ω : Type*} [Fintype Ω]

private theorem bit_triangle (x y z : Ω → Bool) (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) :
    gap (fun _ => True) x z w - gap (fun _ => True) y z w ≤ gap (fun _ => True) x y w := by
  simp only [gap_eq, prob, ← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hw a)
  cases hx : x a <;> cases hy : y a <;> cases hz : z a <;>
    norm_num [flag, hx, hy, hz]

/-- Membership bits under a finite nonnegative measure give all the
required inequalities, including on a posterior fiber of zero mass. -/
def ofWeights (X : ι → Ω → Bool) (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) : Frame ι where
  d i j := gap (fun _ => True) (X i) (X j) w
  b i j := contrast (fun _ => True) (X i) (X j) w
  diag i := by simp [gap_eq, prob, flag]
  triangle i j k := by
    refine abs_sub_le_iff.mpr ⟨bit_triangle (X i) (X j) (X k) w hw, ?_⟩
    refine (bit_triangle (X j) (X i) (X k) w hw).trans_eq ?_
    simp only [gap_eq, ne_comm]
  bound i j := by
    have h₁ := prob_nonneg hw (oriented (fun _ => True) (X i) (X j) true)
    have h₂ := prob_nonneg hw (oriented (fun _ => True) (X i) (X j) false)
    rw [contrast, gap]
    exact abs_sub_le_iff.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩
  subtract i j k := by
    simp only [contrast_eq]
    ring

theorem ofWeights_contrast (X : ι → Ω → Bool) (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a)
    (i j : ι) : (ofWeights X w hw).b i j = bit (X i) w - bit (X j) w := by
  simp [ofWeights, contrast_eq, ones, bit]

theorem ofWeights_distance_le (X : ι → Ω → Bool) (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a)
    (ht : ∑ a, w a ≤ 1) (i j : ι) : (ofWeights X w hw).d i j ≤ 1 := by
  simp only [ofWeights, gap_eq, prob]
  refine (sum_le_sum fun a _ => ?_).trans ht
  exact mul_le_of_le_one_right (hw a) (by unfold flag; split <;> simp)

/-- The observation determined by a probability law on the hidden states. -/
def ofLaw (X : ι → Ω → Bool) (μ : Resample.Law Ω) : Frame ι :=
  ofWeights X μ.p μ.nonneg

end Bits

variable (X : Frame ι) {D L : ℝ} {i j : ι}

def tplus (D : ℝ) (i k : ι) := D + X.d i k + X.b i k / 2

def tminus (D : ℝ) (i k : ι) := D + X.d i k - X.b i k / 2

/-- One coordinate per neighbor, retaining both signs in the product. -/
def product (D : ℝ) (i k : ι) := X.tplus D i k * X.tminus D i k

theorem d_nonneg (i k : ι) : 0 ≤ X.d i k :=
  (abs_nonneg _).trans (X.bound i k)

theorem tplus_lower (D : ℝ) (i k : ι) : D + X.d i k / 2 ≤ X.tplus D i k := by
  unfold tplus
  linarith only [(abs_le.mp (X.bound i k)).1]

theorem tminus_lower (D : ℝ) (i k : ι) : D + X.d i k / 2 ≤ X.tminus D i k := by
  unfold tminus
  linarith only [(abs_le.mp (X.bound i k)).2]

theorem tplus_pos (hD : 0 < D) (i k : ι) : 0 < X.tplus D i k :=
  (add_pos_of_pos_of_nonneg hD (div_nonneg (X.d_nonneg i k) (by norm_num))).trans_le
    (X.tplus_lower D i k)

theorem tminus_pos (hD : 0 < D) (i k : ι) : 0 < X.tminus D i k :=
  (add_pos_of_pos_of_nonneg hD (div_nonneg (X.d_nonneg i k) (by norm_num))).trans_le
    (X.tminus_lower D i k)

theorem product_pos (hD : 0 < D) (i k : ι) : 0 < X.product D i k :=
  mul_pos (X.tplus_pos hD i k) (X.tminus_pos hD i k)

theorem product_self (D : ℝ) (i : ι) : X.product D i i = D * D := by
  have hb : X.b i i = 0 := abs_nonpos_iff.mp ((X.bound i i).trans_eq (X.diag i))
  simp [product, tplus, tminus, hb, X.diag]

private theorem close_reverse (hij : X.d i j ≤ D) : X.d j i ≤ D := by
  have h := (abs_le.mp (X.triangle i j i)).1
  rw [X.diag] at h
  linarith only [h, hij]

private theorem product_compare (hD : 0 < D) (hij : X.d i j ≤ D) (k : ι) :
    X.product D i k ≤ 3 ^ 2 * X.product D j k := by
  have hd := (abs_le.mp (X.triangle i j k)).2
  have hb := X.subtract i j k
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp (X.bound i j)
  have hp : X.tplus D i k ≤ 3 * X.tplus D j k := by
    unfold tplus
    linarith only [hd, hb, hb₂, (abs_le.mp (X.bound j k)).1, X.d_nonneg j k, hij, hD]
  have hm : X.tminus D i k ≤ 3 * X.tminus D j k := by
    unfold tminus
    linarith only [hd, hb, hb₁, (abs_le.mp (X.bound j k)).2, X.d_nonneg j k, hij, hD]
  exact (mul_le_mul hp hm (X.tminus_pos hD i k).le
    ((X.tplus_pos hD i k).le.trans hp)).trans_eq (by unfold product; ring)

private theorem inverse_compare {x y C : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : y ≤ C * x) (s : ℕ) : (x ^ s)⁻¹ ≤ C ^ s * (y ^ s)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hy s), inv_mul_eq_div,
    div_le_iff₀ (pow_pos hx s), ← mul_pow]
  exact pow_le_pow_left₀ hy.le h s

/-- Both signed ratios are compared with the same starting observation. -/
def Ratios (D α : ℝ) (A Y : Frame ι) (i k : ι) : Prop :=
  Close α (A.tplus D i) (A.tminus D i) (Y.tplus D i) (Y.tminus D i) k

/-- The checks at the interval endpoints and at the contact time. -/
def Good (D α : ℝ) (A U W V : Frame ι) (i k : ι) : Prop :=
  Ratios D α A U i k ∧ Ratios D α A W i k ∧ Ratios D α A V i k

private theorem ratio_change {a u w v α : ℝ} (ha : 0 < a) (hα : 0 ≤ α)
    (hsmall : α ≤ 1 / 2) (hu : |u / a - 1| ≤ α) (hw : |w / a - 1| ≤ α)
    (hv : |v / a - 1| ≤ α) : |v - u| ≤ 4 * α * w := by
  have hpoint {x : ℝ} (h : |x / a - 1| ≤ α) : |x - a| ≤ α * a := by
    rwa [div_sub_one ha.ne', abs_div, abs_of_pos ha, div_le_iff₀ ha] at h
  have haw : a ≤ 2 * w := by
    linarith only [(abs_le.mp (hpoint hw)).1, mul_le_mul_of_nonneg_right hsmall ha.le]
  have huv := abs_sub_le v a u
  rw [abs_sub_comm a u] at huv
  linarith only [huv, hpoint hv, hpoint hu, mul_le_mul_of_nonneg_left haw hα]

private theorem abs_sub_two {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) :
    |a - b| ≤ c + d :=
  (show |a - b| ≤ |a| + |b| by simpa using abs_sub_le a 0 b).trans (add_le_add ha hb)

/-- Subtracting the two signed coordinates cancels their distance terms.
The check at contact bounds the otherwise unknown starting coordinates. -/
theorem Good.change {A U W V : Frame ι} {k : ι} {α : ℝ}
    (hg : Good D α A U W V i k) (hD : 0 < D) (hα : 0 ≤ α) (hsmall : α ≤ 1 / 2) :
    |V.b i k - U.b i k| ≤ 8 * α * (D + W.d i k) := by
  obtain ⟨⟨hu₁, hu₂⟩, ⟨hw₁, hw₂⟩, ⟨hv₁, hv₂⟩⟩ := hg
  have hp := ratio_change (A.tplus_pos hD i k) hα hsmall hu₁ hw₁ hv₁
  have hm := ratio_change (A.tminus_pos hD i k) hα hsmall hu₂ hw₂ hv₂
  have he : V.b i k - U.b i k =
      (V.tplus D i k - U.tplus D i k) - (V.tminus D i k - U.tminus D i k) := by
    unfold tplus tminus
    ring
  rw [he]
  exact (abs_sub_two hp hm).trans_eq (by unfold tplus tminus; ring)

/-- A common witness controls the contrast of the two clock endpoints. -/
theorem witness_bound {A B U W V : Frame ι} {k : ι} {r : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hi : W.d i k ≤ L * D) (hj : W.d j k ≤ (L + 1) * D)
    (hgi : Good D (r / (100 * (1 + L))) A U W V i k)
    (hgj : Good D (r / (100 * (1 + L))) B U W V j k) :
    |V.b i j - U.b i j| ≤ r * D := by
  let α := r / (100 * (1 + L))
  have hα : 0 ≤ α := by unfold α; positivity
  have hsmall : α ≤ 1 / 2 := by
    unfold α
    rw [div_le_iff₀ (by positivity)]
    linarith only [hr₁, hL]
  have he : V.b i j - U.b i j =
      (V.b i k - U.b i k) - (V.b j k - U.b j k) := by
    rw [← V.subtract i j k, ← U.subtract i j k]
    ring
  have hscale : 100 * α * (1 + L) * D = r * D := by
    unfold α
    field_simp
  rw [he]
  refine (abs_sub_two (hgi.change hD hα hsmall) (hgj.change hD hα hsmall)).trans ?_
  rw [← hscale]
  linarith only [mul_le_mul_of_nonneg_left hi hα, mul_le_mul_of_nonneg_left hj hα,
    mul_nonneg hα hD.le, mul_nonneg hα (mul_nonneg hL.le hD.le)]

/-- Ratio tolerance with the dyadic neighborhood radius `2 ^ (s + 1)`. -/
def tolerance (s : ℕ) (r : ℝ) : ℝ := r / (100 * (1 + 2 ^ (s + 1)))

/-- Maximum allowed excess before a restart. -/
def threshold (s : ℕ) (r : ℝ) : ℝ := (tolerance s r) ^ 2 / 2 ^ (16 * s)

theorem tolerance_pos (s : ℕ) {r : ℝ} (hr : 0 < r) : 0 < tolerance s r :=
  div_pos hr (by positivity)

theorem tolerance_le_one (s : ℕ) {r : ℝ} (hr : r ≤ 1) : tolerance s r ≤ 1 := by
  rw [tolerance, div_le_iff₀ (by positivity)]
  linarith only [hr, show 0 ≤ (2 : ℝ) ^ (s + 1) by positivity]

theorem threshold_pos (s : ℕ) {r : ℝ} (hr : 0 < r) : 0 < threshold s r :=
  div_pos (pow_pos (tolerance_pos s hr) 2) (by positivity)

variable [Fintype ι]

/-- The excess in one row, always computed relative to its own start. -/
def cost (s : ℕ) (D : ℝ) (A Y : Frame ι) (i : ι) : ℝ :=
  excess s (A.tplus D i) (A.tminus D i) (Y.tplus D i) (Y.tminus D i)

/-- Each signed coordinate costs at most a factor of three. Both the
numerator and the normalizing sum enter the comparison of probabilities. -/
theorem weight_compare (hD : 0 < D) (hij : X.d i j ≤ D) (s : ℕ) (k : ι) :
    weight s (X.product D i) k ≤ (3 : ℝ) ^ (4 * s) * weight s (X.product D j) k := by
  have : Nonempty ι := ⟨i⟩
  have hi := X.product_pos hD i
  have hj := X.product_pos hD j
  have hnum := inverse_compare (hi k) (hj k)
    (X.product_compare hD (X.close_reverse hij) k) s
  have hsum : Z s (X.product D j) ≤ ((3 : ℝ) ^ 2) ^ s * Z s (X.product D i) := by
    rw [Z, Z, mul_sum]
    exact sum_le_sum fun a _ => inverse_compare (hj a) (hi a) (X.product_compare hD hij a) s
  have hp := (inv_pos.mpr (pow_pos (hi k) s)).le.trans hnum
  rw [weight, weight, ← mul_div_assoc, div_le_div_iff₀ (Z_pos s hi) (Z_pos s hj)]
  refine (mul_le_mul hnum hsum (Z_pos s hj).le hp).trans_eq ?_
  rw [show 4 * s = 2 * s + 2 * s by omega, pow_add, pow_mul]
  ring

/-- With the label itself among its neighbors, each point beyond `L D`
has probability at most `(2 / L) ^ (2 * s)`. -/
theorem far_weight (hD : 0 < D) (hL : 0 < L) {k : ι} (hk : L * D < X.d i k) (s : ℕ) :
    weight s (X.product D i) k ≤ (2 / L) ^ (2 * s) := by
  have : Nonempty ι := ⟨i⟩
  have hi := X.product_pos hD i
  have hp : D ≤ 2 / L * X.tplus D i k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    linarith only [hk, hD, X.tplus_lower D i k]
  have hm : D ≤ 2 / L * X.tminus D i k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    linarith only [hk, hD, X.tminus_lower D i k]
  have hself : X.product D i i ≤ (2 / L) ^ 2 * X.product D i k := by
    rw [X.product_self]
    exact (mul_le_mul hp hm hD.le (hD.le.trans hp)).trans_eq (by unfold product; ring)
  have hZ : (X.product D i i ^ s)⁻¹ ≤ Z s (X.product D i) :=
    single_le_sum (f := fun a => (X.product D i a ^ s)⁻¹)
      (fun a _ => (inv_pos.mpr (pow_pos (hi a) s)).le) (mem_univ i)
  rw [weight, div_le_iff₀ (Z_pos s hi), pow_mul]
  exact (inverse_compare (hi k) (hi i) hself s).trans
    (mul_le_mul_of_nonneg_left hZ (pow_nonneg (sq_nonneg _) _))

/-- Tail estimate for the law at one endpoint. -/
theorem far_mass (hD : 0 < D) (hL : 0 < L) (s : ℕ) (i : ι) :
    ∑ k with L * D < X.d i k, weight s (X.product D i) k ≤
      (Fintype.card ι : ℝ) * (2 / L) ^ (2 * s) := by
  refine (sum_le_sum fun k hk => X.far_weight hD hL (mem_filter.mp hk).2 s).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
    (pow_nonneg (div_nonneg (by norm_num) hL.le) _)

/-- Transfer only the second exceptional set. The triangle inequality
controls the distance to the second endpoint without a second tail bound. -/
theorem common_index (hD : 0 < D) (hL : 0 < L) (hij : X.d i j ≤ D)
    {s : ℕ} {ε : ℝ} {I J : Finset ι}
    (hI : ∑ k ∈ I, weight s (X.product D i) k ≤ ε)
    (hJ : ∑ k ∈ J, weight s (X.product D j) k ≤ ε)
    (hmargin : (1 + (3 : ℝ) ^ (4 * s)) * ε +
      (Fintype.card ι : ℝ) * (2 / L) ^ (2 * s) < 1) :
    ∃ k, k ∉ I ∧ k ∉ J ∧ X.d i k ≤ L * D ∧ X.d j k ≤ (L + 1) * D := by
  classical
  have : Nonempty ι := ⟨i⟩
  let w := weight s (X.product D i)
  let far := univ.filter (fun k => L * D < X.d i k)
  have hw (k : ι) : 0 ≤ w k := (weight_pos s (X.product_pos hD i) k).le
  have hone : ∑ k, w k = 1 := weight_total s (X.product_pos hD i)
  have hu (A B : Finset ι) : ∑ k ∈ A ∪ B, w k ≤ ∑ k ∈ A, w k + ∑ k ∈ B, w k :=
    (le_add_of_nonneg_right (sum_nonneg (s := A ∩ B) (fun k _ => hw k))).trans_eq
      (sum_union_inter (s₁ := A) (s₂ := B) (f := w))
  have ht : ∑ k ∈ J, w k ≤ (3 : ℝ) ^ (4 * s) * ε := by
    refine (sum_le_sum fun k _ => X.weight_compare hD hij s k).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hJ (by positivity)
  by_contra hnone
  have hcover : univ ⊆ I ∪ J ∪ far := by
    intro k _
    by_cases hki : k ∈ I
    · exact mem_union_left _ (mem_union_left _ hki)
    by_cases hkj : k ∈ J
    · exact mem_union_left _ (mem_union_right _ hkj)
    by_cases hk : L * D < X.d i k
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ k, hk⟩)
    have hjk : X.d j k ≤ (L + 1) * D := by
      linarith only [(abs_le.mp (X.triangle i j k)).1, hij, le_of_not_gt hk]
    exact False.elim (hnone ⟨k, hki, hkj, le_of_not_gt hk, hjk⟩)
  have hmass : 1 ≤ ε + (3 : ℝ) ^ (4 * s) * ε +
      (Fintype.card ι : ℝ) * (2 / L) ^ (2 * s) := by
    rw [← hone]
    refine (sum_le_sum_of_subset_of_nonneg hcover (fun k _ _ => hw k)).trans ?_
    exact (hu (I ∪ J) far).trans
      (add_le_add ((hu I J).trans (add_le_add hI ht)) (X.far_mass hD hL s i))
  linarith only [hmargin, hmass]

/-- A single close neighbor passes all twelve ratio tests, regardless of
whether the two starts `A` and `B` coincide. -/
theorem common_witness {A B U W V : Frame ι} {α ε : ℝ} {s : ℕ} {I J : Finset ι}
    (hD : 0 < D) (hL : 0 < L) (hij : W.d i j ≤ D)
    (hI : ∑ k ∈ I, weight s (W.product D i) k ≤ ε)
    (hJ : ∑ k ∈ J, weight s (W.product D j) k ≤ ε)
    (hmargin : (1 + (3 : ℝ) ^ (4 * s)) * ε +
      (Fintype.card ι : ℝ) * (2 / L) ^ (2 * s) < 1)
    (hi : ∀ k, k ∉ I → Good D α A U W V i k)
    (hj : ∀ k, k ∉ J → Good D α B U W V j k) :
    ∃ k, W.d i k ≤ L * D ∧ W.d j k ≤ (L + 1) * D ∧
      Good D α A U W V i k ∧ Good D α B U W V j k := by
  obtain ⟨k, hki, hkj, h₁, h₂⟩ := W.common_index hD hL hij hI hJ hmargin
  exact ⟨k, h₁, h₂, hi k hki, hj k hkj⟩

/-- The two exceptional sets and the distance tail leave positive mass
for every positive integer `s` satisfying the indicated cardinality bound. -/
theorem dyadic_margin {s : ℕ} (hs : 1 ≤ s) (hn : Fintype.card ι ≤ 2 ^ (s ^ 2)) :
    (1 + (3 : ℝ) ^ (4 * s)) * (56 / 2 ^ (16 * s)) +
      (Fintype.card ι : ℝ) * (2 / 2 ^ (s + 1)) ^ (2 * s) < 1 := by
  have hbad : (1 + (3 : ℝ) ^ (4 * s)) * (56 / 2 ^ (16 * s)) < 1 / 2 := by
    have hc : (3 : ℝ) ^ (4 * s) ≤ 2 ^ (8 * s) := by
      rw [show 8 * s = 2 * (4 * s) by omega, pow_mul (2 : ℝ)]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hbig : (256 : ℝ) ≤ 2 ^ (8 * s) :=
      calc
        (256 : ℝ) = 2 ^ 8 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity),
      show 16 * s = 8 * s + 8 * s by omega, pow_add]
    have hpos : 0 ≤ (2 : ℝ) ^ (8 * s) := by positivity
    linarith only [hc, hbig, mul_le_mul_of_nonneg_right hbig hpos]
  have hfar : (Fintype.card ι : ℝ) * (2 / 2 ^ (s + 1)) ^ (2 * s) ≤ 1 / 2 := by
    have hc : (Fintype.card ι : ℝ) ≤ 2 ^ (s ^ 2) := by exact_mod_cast hn
    have hbig : (2 : ℝ) ≤ 2 ^ (s ^ 2) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show 1 ≤ s ^ 2 by exact one_le_pow₀ hs)
    have he : (2 : ℝ) / 2 ^ (s + 1) = 1 / 2 ^ s := by rw [pow_succ]; field_simp
    rw [he, one_div_pow, ← pow_mul, show s * (2 * s) = s ^ 2 + s ^ 2 by ring,
      pow_add, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hpos : 0 ≤ (2 : ℝ) ^ (s ^ 2) := by positivity
    linarith only [hc, mul_le_mul_of_nonneg_right hbig hpos]
  linarith only [hbad, hfar]

/-- The pathwise conclusion under the two exceptional-mass bounds. The
observation `W` can be any time of contact between `U` and `V`. -/
theorem pathwise {A B U W V : Frame ι} {r : ℝ} {s : ℕ} {I J : Finset ι}
    (hD : 0 < D) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hs : 1 ≤ s) (hn : Fintype.card ι ≤ 2 ^ (s ^ 2)) (hij : W.d i j ≤ D)
    (hI : ∑ k ∈ I, weight s (W.product D i) k ≤ 56 / 2 ^ (16 * s))
    (hJ : ∑ k ∈ J, weight s (W.product D j) k ≤ 56 / 2 ^ (16 * s))
    (hi : ∀ k, k ∉ I → Good D (r / (100 * (1 + 2 ^ (s + 1)))) A U W V i k)
    (hj : ∀ k, k ∉ J → Good D (r / (100 * (1 + 2 ^ (s + 1)))) B U W V j k) :
    |V.b i j - U.b i j| ≤ r * D := by
  have hL : 0 < (2 : ℝ) ^ (s + 1) := by positivity
  obtain ⟨k, hik, hjk, hgi, hgj⟩ :=
    common_witness hD hL hij hI hJ (dyadic_margin hs hn) hi hj
  exact witness_bound hD hL hr hr₁ hik hjk hgi hgj

/-- The three excess bounds for a single clock imply the exceptional-mass
bound at contact for all six signed ratios. -/
theorem exceptions {A U W V : Frame ι} {r : ℝ} {s : ℕ}
    (hD : 0 < D) (hr : 0 < r) (hr₁ : r ≤ 1) (hs : 1 ≤ s)
    (hu : cost s D A U i ≤ threshold s r) (hw : cost s D A W i ≤ threshold s r)
    (hv : cost s D A V i ≤ threshold s r) :
    ∃ I : Finset ι, (∑ k ∈ I, weight s (W.product D i) k) ≤ 56 / 2 ^ (16 * s) ∧
      ∀ k, k ∉ I → Good D (tolerance s r) A U W V i k := by
  have : Nonempty ι := ⟨i⟩
  exact three_times hs (tolerance_pos s hr) (tolerance_le_one s hr₁)
    (A.tplus_pos hD i) (A.tminus_pos hD i)
    (U.tplus_pos hD i) (U.tminus_pos hD i)
    (W.tplus_pos hD i) (W.tminus_pos hD i)
    (V.tplus_pos hD i) (V.tminus_pos hD i) hu hw hv

/-- Deterministic clock guarantee. Each of the two starts is tested at
the interval endpoints and at the common time of contact. -/
theorem pathwise_excess {A B U W V : Frame ι} {r : ℝ} {s : ℕ}
    (hD : 0 < D) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hs : 1 ≤ s) (hn : Fintype.card ι ≤ 2 ^ (s ^ 2)) (hij : W.d i j ≤ D)
    (hiu : cost s D A U i ≤ threshold s r) (hiw : cost s D A W i ≤ threshold s r)
    (hiv : cost s D A V i ≤ threshold s r) (hju : cost s D B U j ≤ threshold s r)
    (hjw : cost s D B W j ≤ threshold s r) (hjv : cost s D B V j ≤ threshold s r) :
    |V.b i j - U.b i j| ≤ r * D := by
  obtain ⟨I, hI, hi⟩ := exceptions hD hr hr₁ hs hiu hiw hiv
  obtain ⟨J, hJ, hj⟩ := exceptions hD hr hr₁ hs hju hjw hjv
  exact pathwise hD hr hr₁ hs hn hij hI hJ hi hj

end Frame

end

end SFM.Ticks
