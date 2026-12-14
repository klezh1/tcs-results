module

public import SFM.SlabReference
import Mathlib.Tactic.FieldSimp

/-!
# Discarding large slabs and averaging price changes

One reference slab can be inspected at a time. A discarded slab contributes
only through its posterior contrast, since the designated set is unanimous
there. This estimate applies separately to each input. The pairings in the
posterior bound use the signed activation average, with each input divided
by its own scale.
-/

@[expose] public section
namespace SFM.Slab
open Finset Posterior
noncomputable section

variable {α ι σ β Ω J K : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β}

private theorem sum_divisor (S : Finset J) (f : J → ℝ) (d : ℝ) :
    (∑ j ∈ S, f j / d) = (∑ j ∈ S, f j) / d := by
  simp only [div_eq_mul_inv, sum_mul]

namespace Visit
variable (v : Visit D r)

def discarded := univ.filter fun s => 2 * v.allowance s < norm v.b (D.region s)

def discardedPair (z : α → ℝ) : ℝ := ∑ s ∈ v.discarded, D.pairing v.b z s

def keptPair (z : α → ℝ) : ℝ :=
  ∑ s, if 2 * v.allowance s < norm v.b (D.region s) then 0 else D.pairing v.b z s

def centered (p : α → ℝ) (x : α) : ℝ := p x - bit v.X x

theorem pair_partition (z : α → ℝ) :
    v.keptPair z + v.discardedPair z = ∑ x, v.b x * D.contrast z x := by
  rw [← D.sum_pairing, keptPair, discardedPair, discarded, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem discarded_subset : v.discarded ⊆ v.low := by
  intro s hs
  have hm := (mem_filter.mp hs).2
  exact v.low_of_exceptional (by linarith only [hm, v.allowance_nonneg s])

theorem discarded_norm {s : σ} (hs : s ∈ v.discarded) :
    norm v.b (D.region s) ≤ 4 * v.gap := by
  linarith only [(mem_filter.mp hs).2, v.norm_le_gap s]

theorem discarded_contrast (good : v.Retained) (p : α → ℝ) {s : σ}
    (hs : s ∈ v.discarded) {x : α} (hx : x ∈ D.region s) :
    D.contrast (v.centered p) x = D.contrast p x := by
  rw [Layout.contrast, centered, centered, good s (v.discarded_subset hs) x hx, Layout.contrast]
  ring

/-- Pointwise cost of discarding. The typical application has `c = 2 k τ₀`.
The bound uses the count of low slabs, even if that set changes with the input. -/
theorem discarded_bound (good : v.Retained) {N : ℕ} (htail : v.low.card ≤ N)
    (p : α → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ x ∈ D.treated, |D.contrast p x| ≤ c) :
    |v.discardedPair (v.centered p)| ≤ 4 * N * c * v.gap := by
  have hcard : (v.discarded.card : ℝ) ≤ N :=
    Nat.cast_le.mpr ((card_le_card v.discarded_subset).trans htail)
  unfold discardedPair
  calc
    _ ≤ ∑ s ∈ v.discarded, |D.pairing v.b (v.centered p) s| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ v.discarded, 4 * v.gap * c := by
      refine sum_le_sum fun s hs => ?_
      have hz (x : α) (hx : x ∈ D.region s) : |D.contrast (v.centered p) x| ≤ c := by
        rw [v.discarded_contrast good p hs hx]
        exact hp x (mem_biUnion.mpr ⟨s, mem_univ s, hx⟩)
      exact (pairing_bound v.b _ _ hz).trans (mul_le_mul_of_nonneg_right (v.discarded_norm hs) hc)
    _ ≤ (N : ℝ) * (4 * v.gap * c) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (mul_nonneg (by norm_num) v.gap_nonneg) hc)
    _ = _ := by ring

/-! ## Exact one-coordinate sample of the retained part -/

def slabProb (s : σ) := v.allowance s / v.total

def coordProb (s : σ) (x : α) :=
  if 2 * v.allowance s < norm v.b (D.region s) then 0 else |v.b x| / (2 * v.allowance s)

def returned (x : α) := if 0 ≤ v.b x then 2 * v.total else -(2 * v.total)

theorem slabProb_nonneg (s : σ) : 0 ≤ v.slabProb s :=
  div_nonneg (v.allowance_nonneg s) v.total_nonneg

theorem slabProb_sum : (∑ s, v.slabProb s) ≤ 1 := by
  unfold slabProb
  rw [sum_divisor]
  change v.total / v.total ≤ 1
  rcases v.total_nonneg.eq_or_lt with h | h
  · simp [← h]
  exact (div_self h.ne').le

omit [Fintype σ] in
theorem coordProb_nonneg (s : σ) (x : α) : 0 ≤ v.coordProb s x := by
  unfold coordProb
  split
  · exact le_rfl
  exact div_nonneg (abs_nonneg _) (mul_nonneg two_pos.le (v.allowance_nonneg s))

omit [Fintype σ] in
theorem coordProb_sum (s : σ) : (∑ x ∈ D.region s, v.coordProb s x) ≤ 1 := by
  by_cases h : 2 * v.allowance s < norm v.b (D.region s)
  · simp [coordProb, h]
  simp only [coordProb, ite_eq_right h, sum_divisor]
  rcases (v.allowance_nonneg s).eq_or_lt with ha | ha
  · simp [← ha]
  exact (div_le_iff₀ (mul_pos two_pos ha)).mpr ((le_of_not_gt h).trans_eq (one_mul _).symm)

theorem returned_abs (x : α) : |v.returned x| = 2 * v.total := by
  have h := mul_nonneg two_pos.le v.total_nonneg
  unfold returned
  split <;> simp [abs_of_nonneg h]

theorem sampled_coordinate (s : σ) {x : α} (hx : x ∈ D.region s)
    (hs : ¬2 * v.allowance s < norm v.b (D.region s)) :
    v.slabProb s * (v.coordProb s x * v.returned x) = v.b x := by
  by_cases hb : v.b x = 0
  · simp [coordProb, hs, hb]
  have hx' : |v.b x| ≤ norm v.b (D.region s) :=
    single_le_sum (f := fun t => |v.b t|) (fun _ _ => abs_nonneg _) hx
  have ha : 0 < v.allowance s := by
    linarith only [abs_pos.mpr hb, hx', le_of_not_gt hs]
  have ht : 0 < v.total := ha.trans_le
    (single_le_sum (f := v.allowance) (fun i _ => v.allowance_nonneg i) (mem_univ s))
  rw [slabProb, coordProb, ite_eq_right hs, returned]
  split
  next h => rw [abs_of_nonneg h]; field_simp
  next h => rw [abs_of_neg (lt_of_not_ge h)]; field_simp

/-- Pair the sampled one-coordinate vector against any contrast. The remaining
probability at either stage returns zero. The identity includes zero caps. -/
theorem kept_sample (z : α → ℝ) :
    (∑ s, v.slabProb s * ∑ x ∈ D.region s,
      v.coordProb s x * (v.returned x * D.contrast z x)) = v.keptPair z := by
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : 2 * v.allowance s < norm v.b (D.region s)
  · simp [coordProb, hs]
  rw [ite_eq_right hs, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [← mul_assoc (v.coordProb s x), ← mul_assoc, v.sampled_coordinate s hx hs]

end Visit

/-! ## The two averages -/

/-- Average each coordinate over activations while the input is fixed. -/
def average (I : Finset J) (a : J → ℝ) (b : J → α → ℝ) (x : α) :=
  ∑ j ∈ I, a j * b j x

def internal (D : Layout α ι σ) (b z : α → ℝ) :=
  ∑ x, b x * D.contrast z x

omit [Fintype σ] in
theorem average_pairing (D : Layout α ι σ) (I : Finset J) (a : J → ℝ)
    (b : J → α → ℝ) (z : α → ℝ) :
    (∑ j ∈ I, a j * internal D (b j) z) = internal D (average I a b) z := by
  simp only [internal, average, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem Visit.averaged_split (v : Visit D r) (I : Finset J) (a : J → ℝ)
    (b : J → α → ℝ) (z : α → ℝ) :
    (∑ j ∈ I, a j * internal D (b j) z) =
      v.keptPair z + internal D (average I a b - v.b) z + v.discardedPair z := by
  rw [average_pairing]
  simp only [internal, Pi.sub_apply, sub_mul, sum_sub_distrib]
  linarith only [v.pair_partition z]

/-- Normalization occurs separately in each world, inside the posterior sum. -/
def scaledMean (O : Finset Ω) (w θ X : Ω → ℝ) := ∑ o ∈ O, w o * (X o / θ o)

theorem scaledMean_add (O : Finset Ω) (w θ X Y : Ω → ℝ) :
    scaledMean O w θ (fun o => X o + Y o) = scaledMean O w θ X + scaledMean O w θ Y := by
  simp only [scaledMean, add_div, mul_add, sum_add_distrib]

theorem scaledMean_bound {O : Finset Ω} {w θ : Ω → ℝ}
    (hw : ∀ o ∈ O, 0 ≤ w o) (hθ : ∀ o ∈ O, 0 < θ o) {X Y : Ω → ℝ}
    {c : ℝ} (h : ∀ o ∈ O, |X o| ≤ c * Y o) :
    |scaledMean O w θ X| ≤ c * scaledMean O w θ Y := by
  unfold scaledMean
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun o ho => ?_)
  rw [abs_mul, abs_div, abs_of_nonneg (hw o ho), abs_of_pos (hθ o ho), mul_left_comm c,
    ← mul_div_assoc c (Y o)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h o ho) (hθ o ho).le) (hw o ho)

omit [Fintype α] in
private theorem discrepancy_le_mark (X U : Finset α) {x y : α} (hx : x ∈ U) :
    Pressure.disagreement X x y ≤ Pressure.splitMark X U y := by
  unfold Pressure.splitMark
  by_cases h : X ∩ U = (if y ∈ X then U else ∅)
  · rw [ite_eq_left h]
    by_cases hy : y ∈ X
    · rw [ite_eq_left hy] at h
      have hx' := (mem_inter.mp (h.symm ▸ hx : x ∈ X ∩ U)).1
      simp [Pressure.disagreement, bit, hx', hy]
    · rw [ite_eq_right hy] at h
      have hx' : x ∉ X := fun hX => notMem_empty _ (h ▸ (mem_inter.mpr ⟨hX, hx⟩ : x ∈ X ∩ U))
      simp [Pressure.disagreement, bit, hx', hy]
  rw [ite_eq_right h]
  exact Pressure.disagreement_le_one _ _ _

section PosteriorBounds
variable (V : Ω → Visit D r) (O : Finset Ω) (w : Ω → ℝ)

def means (x : α) := ∑ o ∈ O, w o * bit (V o).X x

/-- Connectivity and a bound on the number of edges suffice for the posterior
contrast. The weights refer to the same retained posterior for every slab. -/
theorem contrast_from_edges (hw : ∀ o ∈ O, 0 ≤ w o) (E : ι → Finset (α × α))
    {k τ : ℝ} (hτ : 0 ≤ τ)
    (hedge : ∀ i, (∃ x ∈ D.A i, x ∈ D.treated) →
      Pressure.Spans (D.A i) (E i) ∧ ((E i).card : ℝ) ≤ k ∧
      ∀ e ∈ E i, (∑ o ∈ O, w o * Pressure.disagreement (V o).X e.1 e.2) ≤ 2 * τ) :
    ∀ x ∈ D.treated, |D.contrast (means V O w) x| ≤ 2 * k * τ := by
  intro x hx
  obtain ⟨i, _, hi⟩ := (mem_cover_iff D.A D.order x).mp (D.full.symm ▸ mem_univ x)
  obtain ⟨hs, hsize, he⟩ := hedge i ⟨x, hi, hx⟩
  rw [Layout.contrast, D.same i x hi, means, means, ← sum_sub_distrib]
  calc
    _ ≤ ∑ o ∈ O, w o * ∑ e ∈ E i, Pressure.disagreement (V o).X e.1 e.2 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun o ho => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw o ho)]
      apply mul_le_mul_of_nonneg_left _ (hw o ho)
      exact (discrepancy_le_mark _ _ hi).trans (Pressure.splitMark_le_edges hs (D.inside i) _)
    _ ≤ ∑ _e ∈ E i, 2 * τ := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_le_sum he
    _ ≤ 2 * k * τ := by
      rw [sum_const, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hsize hτ]

/-- The two signed experiments control the retained reference and its change.
The discard term is bounded separately in each input. In particular neither
the posterior nor the signed activation average is replaced by a worst order. -/
theorem internal_estimate (θ : Ω → ℝ) (hw : ∀ o ∈ O, 0 ≤ w o)
    (hθ : ∀ o ∈ O, 0 < θ o) {N : ℕ}
    (good : ∀ o ∈ O, (V o).Retained) (htail : ∀ o ∈ O, (V o).low.card ≤ N)
    {k τ : ℝ} (hk : 0 ≤ k) (hτ : 0 ≤ τ)
    (hp : ∀ x ∈ D.treated, |D.contrast (means V O w) x| ≤ 2 * k * τ)
    (I : Finset J) (a : J → ℝ) (b : Ω → J → α → ℝ)
    {e₀ e₁ : ℝ}
    (href : |scaledMean O w θ (fun o => (V o).keptPair ((V o).centered (means V O w)))| ≤ e₀)
    (hchange : |scaledMean O w θ (fun o =>
      internal D (average I a (b o) - (V o).b) ((V o).centered (means V O w)))| ≤ e₁) :
    |scaledMean O w θ (fun o =>
      ∑ j ∈ I, a j * internal D (b o j) ((V o).centered (means V O w)))| ≤
      e₀ + e₁ + 8 * N * k * τ * scaledMean O w θ (fun o => (V o).gap) := by
  have hdisc : |scaledMean O w θ (fun o =>
      (V o).discardedPair ((V o).centered (means V O w)))| ≤
      8 * N * k * τ * scaledMean O w θ (fun o => (V o).gap) := by
    apply scaledMean_bound hw hθ
    intro o ho
    have h := (V o).discarded_bound (good o ho) (htail o ho) _
      (mul_nonneg (mul_nonneg two_pos.le hk) hτ) hp
    linarith only [h]
  have he (o : Ω) := (V o).averaged_split I a (b o) ((V o).centered (means V O w))
  simp_rw [he, scaledMean_add]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add href hchange)) hdisc)

end PosteriorBounds

/-! ## Bounds after averaging the lifted vectors -/

/-- A signed pair of original labels. The labels are allowed to coincide. -/
def signedPair (x y : α) (c : ℝ) (i : α) : ℝ :=
  (if i = x then c else 0) - (if i = y then c else 0)

theorem signedPair_norm (x y : α) (c : ℝ) : norm (signedPair x y c) univ ≤ 2 * |c| := by
  unfold norm signedPair
  apply (sum_le_sum (fun i _ => abs_sub (if i = x then c else 0) (if i = y then c else 0))).trans
  simp only [sum_add_distrib, apply_ite abs, abs_zero, sum_ite_eq', mem_univ, ↓reduceIte, two_mul]
  exact le_rfl

theorem signedMean_norm (T : Finset K) (p : K → ℝ) (x y : K → α) (c : K → ℝ)
    (hp : ∀ k ∈ T, 0 ≤ p k) (ht : ∑ k ∈ T, p k ≤ 1)
    {C : ℝ} (hc : 0 ≤ C) (hcap : ∀ k ∈ T, |c k| ≤ C) :
    norm (average T p (fun k => signedPair (x k) (y k) (c k))) univ ≤ 2 * C := by
  unfold norm average
  calc
    _ ≤ ∑ i, ∑ k ∈ T, |p k * signedPair (x k) (y k) (c k) i| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ T, p k * (2 * C) := by
      rw [sum_comm]
      refine sum_le_sum fun k hk => ?_
      simp only [abs_mul, abs_of_nonneg (hp k hk), ← mul_sum]
      exact mul_le_mul_of_nonneg_left ((signedPair_norm _ _ _).trans
        (mul_le_mul_of_nonneg_left (hcap k hk) two_pos.le)) (hp k hk)
    _ ≤ 2 * C := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (mul_nonneg two_pos.le hc) ht

omit [DecidableEq α] in
theorem norm_change (b b' : α → ℝ) (S : Finset α) :
    norm b' S ≤ norm b S + norm (b' - b) univ := by
  calc
    _ ≤ norm b S + norm (b' - b) S := by
      rw [norm, norm, norm, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      have h := abs_sub_abs_le_abs_sub (b' x) (b x)
      exact (sub_le_iff_le_add'.mp h)
    _ ≤ _ := add_le_add le_rfl
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => abs_nonneg _))

/-- For a small internal contrast, take the activation average before applying
the norm estimate. The norm of each separate order can be much larger. -/
theorem average_internal_error (D : Layout α ι σ) (I : Finset J) (a : J → ℝ)
    (b : J → α → ℝ) (z : α → ℝ) {c : ℝ}
    (hz : ∀ x ∈ D.treated, |D.contrast z x| ≤ c) :
    |∑ j ∈ I, a j * internal D (b j) z| ≤ norm (average I a b) D.treated * c := by
  rw [average_pairing, internal, ← D.sum_pairing]
  unfold Layout.pairing
  rw [← D.sum_regions]
  exact pairing_bound _ _ _ hz

namespace Visit
variable (v : Visit D r) (I : Finset J) (a : J → ℝ) (b : J → α → ℝ)

def activationSlack :=
  ∑ j ∈ I, a j * (v.f v.X - ∑ x ∈ v.X, b j x)

omit [Fintype σ] in
theorem activationSlack_nonneg (ha : ∀ j ∈ I, 0 ≤ a j)
    (hb : ∀ j ∈ I, IsBase v.f (b j)) : 0 ≤ v.activationSlack I a b :=
  sum_nonneg fun j hj => mul_nonneg (ha j hj) (sub_nonneg.mpr ((hb j hj).1 v.X))

omit [Fintype σ] in
theorem activation_identity (ha : ∑ j ∈ I, a j = 1) :
    v.gap + v.activationSlack I a b = v.score - ∑ x ∈ v.X, average I a b x := by
  simp only [gap, activationSlack, average, mul_sub, sum_sub_distrib, mul_sum]
  rw [← sum_mul, ha, one_mul, sum_comm (s := I)]
  ring

omit [Fintype σ] in
theorem activation_bound (ha : ∑ j ∈ I, a j = 1) :
    v.gap + v.activationSlack I a b ≤ v.quotientNorm + norm (average I a b) univ := by
  rw [v.activation_identity I a b ha, sub_eq_add_neg]
  apply add_le_add
  · refine sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact (mul_le_of_le_one_right (abs_nonneg (v.g i)) (D.hi i)).trans'
      (mul_le_mul_of_nonneg_right (le_abs_self _) (D.lo i))
  · apply (neg_le_abs _).trans
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ v.X) (fun _ _ _ => abs_nonneg _)

/-- The hypothesis on the change is about the norm of the signed average.
`signedMean_norm` discharges it when a bounded signed-pair sample is supplied. -/
theorem averaged_norms (ha : ∑ j ∈ I, a j = 1)
    (s : Scale ι) {B M R : ℝ} (hB : 0 ≤ B)
    (hM : Transport.W s.cost (balanced v.g) ≤ M)
    (good : v.Retained) (hz : 0 < v.theta s B M) {N : ℕ} (htail : v.low.card ≤ N)
    (hchange : norm (average I a b - v.b) univ ≤ R) :
    norm (average I a b) D.treated ≤ v.total + 2 * N * v.gap + R ∧
    norm (average I a b) univ / v.theta s B M ≤ (1 + 2 * N) * factor D s + R / v.theta s B M ∧
    (v.gap + v.activationSlack I a b) / v.theta s B M ≤
      (2 + 2 * N) * factor D s + R / v.theta s B M := by
  have hn : (v.low.card : ℝ) ≤ N := Nat.cast_le.mpr htail
  have htn := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn two_pos.le) v.gap_nonneg
  have hfull : norm (average I a b) univ / v.theta s B M ≤
      (1 + 2 * N) * factor D s + R / v.theta s B M := by
    have h := (norm_change v.b (average I a b) univ).trans (add_le_add le_rfl hchange)
    apply (div_le_div_of_nonneg_right h hz.le).trans
    rw [add_div]
    exact add_le_add (v.positive_scale s hB hM good hz htail).2 le_rfl
  refine ⟨?_, hfull, ?_⟩
  · apply (norm_change v.b (average I a b) D.treated).trans
    exact add_le_add (v.treated_norm.trans (add_le_add le_rfl htn)) hchange
  · have hq : v.quotientNorm / v.theta s B M ≤ factor D s :=
      (div_le_iff₀ hz).mpr ((le_add_of_nonneg_right v.total_nonneg).trans (v.scale_bound s hB hM))
    apply (div_le_div_of_nonneg_right (v.activation_bound I a b ha) hz.le).trans
    rw [add_div]
    linarith only [hq, hfull]

end Visit

end
end SFM.Slab
