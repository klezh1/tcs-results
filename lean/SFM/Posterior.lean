module

public import SFM.Lovasz

/-!
# Finite posterior prices and exact recovery

Take a probability distribution on a finite family of tables, each with a
designated minimizer. Sort the coordinates by posterior inclusion probability.
For each table the resulting greedy prices give a pointwise identity between
the centered linear form and the sum of two nonnegative quantities. One is
the regret of the Lovász extension, the other is the base slack.

The same threshold can be applied to every table. In particular every threshold
in `(0, 1]` is optimal in all positive-weight worlds when the prices are common.
-/

@[expose] public section
namespace SFM.Posterior
open Finset Widths SignBase Greedy

noncomputable section

variable {α β Ω : Type*}

/-- A prefix of the full rank order, allowing both endpoints. -/
def IsPrefix [LinearOrder β] (r : α ↪ β) (S : Finset α) : Prop :=
  ∀ i ∈ S, ∀ j, r j < r i → j ∈ S

theorem threshold_prefix [LinearOrder β] [Fintype α] (r : α ↪ β) {p : α → ℝ}
    (hr : ∀ i j, r i < r j → p j ≤ p i) (t : ℝ) : IsPrefix r (upperSet p t) := by
  intro i hi j hji
  exact (mem_upperSet _ _ _).mpr (((mem_upperSet _ _ _).mp hi).trans (hr j i hji))

section Thresholds
variable [Fintype α] {p : α → ℝ} {t : ℝ}

/-- Include the cube endpoints even when neither occurs as a coordinate. -/
def cubeLevels (p : α → ℝ) : Finset ℝ := insert 0 (insert 1 (levels p))

/-- Positive upper endpoints of the intervals on which the threshold set is fixed. -/
def cuts (p : α → ℝ) : Finset ℝ := (cubeLevels p).filter (0 < ·)

def weight (p : α → ℝ) (t : ℝ) : ℝ := levelGap (cubeLevels p) t

theorem mem_cubeLevels (p : α → ℝ) (i : α) : p i ∈ cubeLevels p :=
  mem_insert_of_mem (mem_insert_of_mem (mem_levels p i))

theorem cubeLevels_le_one (hp : ∀ i, p i ≤ 1) (ht : t ∈ cubeLevels p) : t ≤ 1 := by
  rcases mem_insert.mp ht with rfl | ht
  · exact zero_le_one
  rcases mem_insert.mp ht with rfl | ht
  · exact le_rfl
  obtain ⟨i, _, rfl⟩ := mem_image.mp ht
  exact hp i

theorem weight_pos (ht : t ∈ cuts p) : 0 < weight p t := by
  have hn : ((cubeLevels p).filter (· < t)).Nonempty :=
    ⟨0, mem_filter.mpr ⟨by simp [cubeLevels], (mem_filter.mp ht).2⟩⟩
  rw [weight, levelGap, dite_eq_left hn]
  exact sub_pos.mpr (mem_filter.mp (max'_mem _ hn)).2

theorem sum_weight (hp : ∀ i, p i ≤ 1) : ∑ t ∈ cuts p, weight p t = 1 := by
  have he : cuts p = (cubeLevels p).filter (fun t => 0 < t ∧ t ≤ 1) := by
    ext t
    simp only [cuts, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2, cubeLevels_le_one hp h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
  rw [he]
  exact (sum_levelGap (R := cubeLevels p) (by simp [cubeLevels])
    (by simp [cubeLevels]) zero_le_one).trans (sub_zero _)

/-- Every threshold in the half-open unit interval is represented by a positive weight.
This includes the empty and full cuts when they occur. -/
theorem threshold_in_cuts (p : α → ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ c ∈ cuts p, upperSet p c = upperSet p t := by
  let C := (cubeLevels p).filter fun c => t ≤ c
  have hn : C.Nonempty := ⟨1, mem_filter.mpr ⟨by simp [cubeLevels], ht'⟩⟩
  obtain ⟨hc, htc⟩ := mem_filter.mp (min'_mem C hn)
  refine ⟨C.min' hn, mem_filter.mpr ⟨hc, ht.trans_le htc⟩, ?_⟩
  ext i
  rw [mem_upperSet, mem_upperSet]
  exact ⟨fun hi => htc.trans hi,
    fun hi => min'_le C (p i) (mem_filter.mpr ⟨mem_cubeLevels p i, hi⟩)⟩

variable [DecidableEq α] {f : Finset α → ℝ} {X : Finset α}

/-- On the unit cube the threshold formula is a convex combination which includes
the empty and full sets with their correct endpoint weights. -/
theorem lovasz_eq_layers (he : f ∅ = 0) (hp : ∀ i, 0 ≤ p i) :
    lovasz f p = ∑ t ∈ cuts p, weight p t * f (upperSet p t) := by
  rw [Lovasz.common_levels he p (cubeLevels p) (mem_insert_self 0 _) hp (mem_cubeLevels p),
    zero_mul, zero_add]
  rfl

theorem regret_eq_layers (he : f ∅ = 0) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (X : Finset α) :
    lovasz f p - f X = ∑ t ∈ cuts p, weight p t * (f (upperSet p t) - f X) := by
  simp_rw [mul_sub, sum_sub_distrib]
  rw [← sum_mul, sum_weight hp', one_mul, lovasz_eq_layers he hp]

theorem regret_nonneg (he : f ∅ = 0) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (hX : IsMinimizer f X) : 0 ≤ lovasz f p - f X := by
  rw [regret_eq_layers he hp hp']
  exact sum_nonneg fun _ ht => mul_nonneg (weight_pos ht).le (sub_nonneg.mpr (hX _))

/-- At zero regret every positive threshold up to and including one minimizes the table.
This implication requires no rounding or lower bound on a nonzero gap. -/
theorem threshold_minimizer (he : f ∅ = 0) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (hX : IsMinimizer f X) (hz : lovasz f p - f X = 0) (ht : 0 < t) (ht' : t ≤ 1) :
    IsMinimizer f (upperSet p t) := by
  obtain ⟨c, hc, heq⟩ := threshold_in_cuts p ht ht'
  have hn : ∀ c ∈ cuts p, 0 ≤ weight p c * (f (upperSet p c) - f X) :=
    fun _ hm => mul_nonneg (weight_pos hm).le (sub_nonneg.mpr (hX _))
  rw [regret_eq_layers he hp hp'] at hz
  have hzero := (sum_eq_zero_iff_of_nonneg hn).mp hz c hc
  have hec := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (weight_pos hc).ne')
  rw [heq] at hec
  exact fun S => hec.le.trans (hX S)

end Thresholds

variable [DecidableEq α]

/-- A coordinate of the indicator vector of `X`. -/
def bit (X : Finset α) (i : α) : ℝ := if i ∈ X then 1 else 0

theorem bit_nonneg (X : Finset α) (i : α) : 0 ≤ bit X i := by
  unfold bit
  split <;> simp

theorem bit_le_one (X : Finset α) (i : α) : bit X i ≤ 1 := by
  unfold bit
  split <;> simp

theorem marginal_prefixes [Fintype α] [LinearOrder β] (r : α ↪ β) (i : α) :
    IsPrefix r (univ.filter (fun j => r j < r i)) ∧
    IsPrefix r (insert i (univ.filter (fun j => r j < r i))) := by
  have hpre : IsPrefix r (univ.filter (fun j => r j < r i)) := by
    intro j hj k hkj
    exact mem_filter.mpr ⟨mem_univ k, hkj.trans (mem_filter.mp hj).2⟩
  refine ⟨hpre, ?_⟩
  intro j hj k hkj
  apply mem_insert_of_mem
  rcases mem_insert.mp hj with rfl | hj
  · exact mem_filter.mpr ⟨mem_univ _, hkj⟩
  exact hpre j hj k hkj

/-- The pointwise identity uses a greedy vector sorting the proposed center,
irrespective of which minimizer has been designated. -/
theorem greedy_price_identity [Fintype α] [LinearOrder β] (r : α ↪ β)
    {f : Finset α → ℝ} (he : f ∅ = 0) (p : α → ℝ) (hr : ∀ i j, r i < r j → p j ≤ p i)
    (X : Finset α) :
    (∑ i, greedyOn r f univ i * (p i - bit X i)) =
      (lovasz f p - f X) + residual f (greedyOn r f univ) X := by
  have hbit (i : α) : greedyOn r f univ i * bit X i =
      if i ∈ X then greedyOn r f univ i else 0 := by
    by_cases hi : i ∈ X <;> simp [bit, hi]
  simp_rw [mul_sub, hbit, sum_sub_distrib]
  rw [sum_ite_mem, univ_inter, greedyOn_attains r he p hr, residual]
  simp_rw [mul_comm (p _)]
  ring

/-- Finite posterior on normalized tables with one designated minimizer per world.
Zero-probability worlds are allowed. -/
structure Model (Ω α : Type*) [Fintype Ω] [DecidableEq α] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1
  f : Ω → Finset α → ℝ
  normalized : ∀ ω, f ω ∅ = 0
  submodular : ∀ ω, IsSubmodular (f ω)
  X : Ω → Finset α
  minimizes : ∀ ω, IsMinimizer (f ω) (X ω)

namespace Model
variable [Fintype Ω] (D : Model Ω α)

def expect (z : Ω → ℝ) : ℝ := ∑ ω, D.w ω * z ω

def mean (i : α) : ℝ := D.expect fun ω => bit (D.X ω) i

theorem mean_nonneg (i : α) : 0 ≤ D.mean i :=
  sum_nonneg fun ω _ => mul_nonneg (D.nonneg ω) (bit_nonneg _ _)

theorem mean_le_one (i : α) : D.mean i ≤ 1 := by
  calc
    _ ≤ ∑ ω, D.w ω :=
      sum_le_sum fun ω _ => mul_le_of_le_one_right (D.nonneg ω) (bit_le_one _ _)
    _ = 1 := D.total

theorem centered_mean (i : α) :
    D.expect (fun ω => D.mean i - bit (D.X ω) i) = 0 := by
  unfold expect
  simp_rw [mul_sub, sum_sub_distrib]
  rw [← sum_mul, D.total, one_mul]
  exact sub_self _

theorem abs_centered_le (ω : Ω) (i : α) : |D.mean i - bit (D.X ω) i| ≤ 1 := by
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ (bit_nonneg _ _)).trans (D.mean_le_one i),
    (sub_le_self _ (D.mean_nonneg i)).trans (bit_le_one _ _)⟩

theorem expect_nonneg {z : Ω → ℝ} (hz : ∀ ω, 0 ≤ z ω) : 0 ≤ D.expect z :=
  sum_nonneg fun ω _ => mul_nonneg (D.nonneg ω) (hz ω)

theorem zero_of_expect_zero {z : Ω → ℝ} (hn : ∀ ω, 0 ≤ z ω) (hz : D.expect z = 0)
    {ω : Ω} (hw : 0 < D.w ω) : z ω = 0 := by
  have hnn : ∀ ω ∈ univ, 0 ≤ D.w ω * z ω := fun ω _ => mul_nonneg (D.nonneg ω) (hn ω)
  have he := (sum_eq_zero_iff_of_nonneg hnn).mp hz ω (mem_univ _)
  exact (mul_eq_zero.mp he).resolve_left hw.ne'

variable [Fintype α]

theorem common_term_zero (y : α → ℝ) :
    D.expect (fun ω => ∑ i, y i * (D.mean i - bit (D.X ω) i)) = 0 := by
  unfold expect
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  simp_rw [mul_left_comm _ (y i), ← mul_sum]
  exact mul_eq_zero_of_right _ (D.centered_mean i)

def regret (ω : Ω) : ℝ := lovasz (D.f ω) D.mean - D.f ω (D.X ω)

theorem regret_nonneg (ω : Ω) : 0 ≤ D.regret ω :=
  Posterior.regret_nonneg (D.normalized ω) D.mean_nonneg D.mean_le_one (D.minimizes ω)

variable [LinearOrder β] (r : α ↪ β)

def price (ω : Ω) : α → ℝ := greedyOn r (D.f ω) univ

def slack (ω : Ω) : ℝ := residual (D.f ω) (D.price r ω) (D.X ω)

theorem slack_nonneg (ω : Ω) : 0 ≤ D.slack r ω :=
  residual_nonneg (isBase_greedyOn r (D.submodular ω) (D.normalized ω)) (D.X ω)

theorem price_identity (hr : ∀ i j, r i < r j → D.mean j ≤ D.mean i) (ω : Ω) :
    (∑ i, D.price r ω i * (D.mean i - bit (D.X ω) i)) = D.regret ω + D.slack r ω ∧
    0 ≤ D.regret ω ∧ 0 ≤ D.slack r ω :=
  ⟨greedy_price_identity r (D.normalized ω) D.mean hr (D.X ω),
    D.regret_nonneg ω, D.slack_nonneg r ω⟩

/-- The two expected gaps equal a centered price correlation.
Any fixed common vector can be subtracted from all the prices. -/
theorem expected_gap_identity (hr : ∀ i j, r i < r j → D.mean j ≤ D.mean i) (y : α → ℝ) :
    D.expect D.regret + D.expect (D.slack r) =
      D.expect (fun ω => ∑ i, (D.price r ω i - y i) * (D.mean i - bit (D.X ω) i)) := by
  have he (ω : Ω) : (∑ i, (D.price r ω i - y i) * (D.mean i - bit (D.X ω) i)) =
      D.regret ω + D.slack r ω - ∑ i, y i * (D.mean i - bit (D.X ω) i) := by
    simp_rw [sub_mul, sum_sub_distrib]
    rw [(D.price_identity r hr ω).1]
  have hz := D.common_term_zero y
  unfold expect at hz ⊢
  simp_rw [he, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  simp_rw [mul_sub, sum_sub_distrib] at hz
  rw [hz, sub_zero]

theorem expected_gap_le_weighted_l1 (hr : ∀ i j, r i < r j → D.mean j ≤ D.mean i)
    (y : α → ℝ) :
    D.expect D.regret + D.expect (D.slack r) ≤
      D.expect (fun ω => ∑ i, |D.price r ω i - y i| * |D.mean i - bit (D.X ω) i|) := by
  rw [D.expected_gap_identity r hr y]
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (D.nonneg ω)
  rw [← abs_mul]
  exact le_abs_self _

/-- Closeness to any common vector in expected ℓ¹ controls regret and slack together. -/
theorem expected_gap_le_l1 (hr : ∀ i j, r i < r j → D.mean j ≤ D.mean i) (y : α → ℝ) :
    D.expect D.regret + D.expect (D.slack r) ≤
      D.expect (fun ω => ∑ i, |D.price r ω i - y i|) := by
  apply (D.expected_gap_le_weighted_l1 r hr y).trans
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (D.nonneg ω)
  exact mul_le_of_le_one_right (abs_nonneg _) (D.abs_centered_le ω i)

/-- Vanishing expected regret suffices for simultaneous exact recovery by thresholding. -/
theorem exact_of_zero_regret (hz : D.expect D.regret = 0) {ω : Ω} (hw : 0 < D.w ω)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : IsMinimizer (D.f ω) (upperSet D.mean t) :=
  threshold_minimizer (D.normalized ω) D.mean_nonneg D.mean_le_one (D.minimizes ω)
    (D.zero_of_expect_zero D.regret_nonneg hz hw) ht ht'

theorem exact_of_zero_gap (hz : D.expect D.regret + D.expect (D.slack r) = 0)
    {ω : Ω} (hw : 0 < D.w ω) :
    D.slack r ω = 0 ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → IsMinimizer (D.f ω) (upperSet D.mean t) := by
  obtain ⟨hr, hs⟩ := (add_eq_zero_iff_of_nonneg (D.expect_nonneg D.regret_nonneg)
    (D.expect_nonneg (D.slack_nonneg r))).mp hz
  exact ⟨D.zero_of_expect_zero (D.slack_nonneg r) hs hw,
    fun _ ht ht' => D.exact_of_zero_regret hr hw ht ht'⟩

/-- If all surviving tables give the same greedy prices in the mean order, every
positive unit threshold is a simultaneous exact answer on the entire support. -/
theorem common_prices (hr : ∀ i j, r i < r j → D.mean j ≤ D.mean i)
    (y : α → ℝ) (hy : ∀ ω, 0 < D.w ω → D.price r ω = y) :
    ∀ ω, 0 < D.w ω → D.slack r ω = 0 ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → IsMinimizer (D.f ω) (upperSet D.mean t) := by
  have hzero : D.expect (fun ω => ∑ i, |D.price r ω i - y i|) = 0 := by
    apply sum_eq_zero
    intro ω _
    rcases (D.nonneg ω).eq_or_lt with hw | hw
    · rw [← hw, zero_mul]
    · simp [hy ω hw]
  have hle := (D.expected_gap_le_l1 r hr y).trans hzero.le
  have hge := add_nonneg (D.expect_nonneg D.regret_nonneg) (D.expect_nonneg (D.slack_nonneg r))
  exact fun _ hw => D.exact_of_zero_gap r (le_antisymm hle hge) hw

/-- An upper bound using the coordinate ranges on the support. Variation on
coordinates fixed by the posterior costs nothing. -/
theorem expected_gap_le_ranges (hr : ∀ i j, r i < r j → D.mean j ≤ D.mean i)
    (lo hi : α → ℝ) (hb : ∀ ω, 0 < D.w ω → ∀ i,
      lo i ≤ D.price r ω i ∧ D.price r ω i ≤ hi i) :
    D.expect D.regret + D.expect (D.slack r) ≤
      ∑ i, D.mean i * (1 - D.mean i) * (hi i - lo i) := by
  rw [D.expected_gap_identity r hr lo]
  unfold expect
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  have hc : D.expect (fun ω => 1 - bit (D.X ω) i) = 1 - D.mean i := by
    unfold expect
    simp_rw [mul_sub, mul_one, sum_sub_distrib, D.total]
    rfl
  calc
    _ ≤ ∑ ω, D.w ω * ((1 - bit (D.X ω) i) * ((hi i - lo i) * D.mean i)) := by
      refine sum_le_sum fun ω _ => ?_
      rcases (D.nonneg ω).eq_or_lt with hw | hw
      · rw [← hw, zero_mul, zero_mul]
      obtain ⟨hl, hu⟩ := hb ω hw i
      apply mul_le_mul_of_nonneg_left _ hw.le
      by_cases hmem : i ∈ D.X ω
      · simp only [bit, ite_eq_left hmem, sub_self, zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl)
          (sub_nonpos.mpr (D.mean_le_one i))
      · simp only [bit, ite_eq_right hmem, sub_zero, one_mul]
        exact mul_le_mul_of_nonneg_right (sub_le_sub hu (le_refl (lo i))) (D.mean_nonneg i)
    _ = D.expect (fun ω => 1 - bit (D.X ω) i) * ((hi i - lo i) * D.mean i) := by
      unfold expect
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    _ = D.mean i * (1 - D.mean i) * (hi i - lo i) := by rw [hc]; ring

/-- The threshold is common to all worlds. Its guarantee is in expectation. -/
theorem exists_common_threshold :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      D.expect (fun ω => D.f ω (upperSet D.mean t) - D.f ω (D.X ω)) ≤ D.expect D.regret := by
  let L := fun t => D.expect (fun ω => D.f ω (upperSet D.mean t) - D.f ω (D.X ω))
  have hne : (cuts D.mean).Nonempty := ⟨1, by simp [cuts, cubeLevels]⟩
  obtain ⟨t, ht, hmin⟩ := exists_min_image _ L hne
  refine ⟨t, (mem_filter.mp ht).2, cubeLevels_le_one D.mean_le_one (mem_filter.mp ht).1, ?_⟩
  calc
    L t = (∑ c ∈ cuts D.mean, weight D.mean c) * L t := by rw [sum_weight D.mean_le_one, one_mul]
    _ ≤ ∑ c ∈ cuts D.mean, weight D.mean c * L c := by
      rw [sum_mul]
      exact sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hmin _ hc) (weight_pos hc).le
    _ = D.expect D.regret := by
      have he (ω : Ω) : D.regret ω =
          ∑ c ∈ cuts D.mean, weight D.mean c * (D.f ω (upperSet D.mean c) - D.f ω (D.X ω)) :=
        regret_eq_layers (D.normalized ω) D.mean_nonneg D.mean_le_one (D.X ω)
      unfold L expect
      simp_rw [he, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem exists_threshold_le_l1 (hr : ∀ i j, r i < r j → D.mean j ≤ D.mean i) (y : α → ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      D.expect (fun ω => D.f ω (upperSet D.mean t) - D.f ω (D.X ω)) + D.expect (D.slack r) ≤
        D.expect (fun ω => ∑ i, |D.price r ω i - y i|) := by
  obtain ⟨t, ht, ht', hle⟩ := D.exists_common_threshold
  exact ⟨t, ht, ht', (add_le_add hle le_rfl).trans (D.expected_gap_le_l1 r hr y)⟩

/-- After observing the prefix chain, its table of replies is common to the surviving
worlds. If the order still sorts the updated means, any least-value measured prefix
is an exact minimizer on the whole support. -/
theorem best_measured_prefix (hr : ∀ i j, r i < r j → D.mean j ≤ D.mean i)
    (v : Finset α → ℝ) (hv : ∀ ω, 0 < D.w ω → ∀ S, IsPrefix r S → D.f ω S = v S)
    {S : Finset α} (hS : IsPrefix r S) (hbest : ∀ T, IsPrefix r T → v S ≤ v T) :
    ∀ ω, 0 < D.w ω → IsMinimizer (D.f ω) S := by
  have hy (ω : Ω) (hw : 0 < D.w ω) : D.price r ω = greedyOn r v univ := by
    funext i
    obtain ⟨ha, hb⟩ := marginal_prefixes r i
    simp only [price, greedyOn, hv ω hw _ ha, hv ω hw _ hb]
  intro ω hw
  have hopt := (D.common_prices r hr _ hy ω hw).2 1 zero_lt_one le_rfl
  have hpre := threshold_prefix r hr 1
  intro T
  calc
    _ = v S := hv ω hw _ hS
    _ ≤ v (upperSet D.mean 1) := hbest _ hpre
    _ = D.f ω (upperSet D.mean 1) := (hv ω hw _ hpre).symm
    _ ≤ _ := hopt T

/-- If the measured prefixes can each err by at most `ε`, the total expected
gap is at most `n ε`. The range estimate saves a factor of two over applying the
coordinatewise ℓ¹ bound directly to consecutive differences. -/
theorem expected_gap_le_prefix_error (hr : ∀ i j, r i < r j → D.mean j ≤ D.mean i)
    (v : Finset α → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hv : ∀ ω, 0 < D.w ω → ∀ S, IsPrefix r S → |D.f ω S - v S| ≤ ε) :
    D.expect D.regret + D.expect (D.slack r) ≤ (Fintype.card α : ℝ) * ε := by
  let y := greedyOn r v univ
  have hb (ω : Ω) (hw : 0 < D.w ω) (i : α) :
      y i - 2 * ε ≤ D.price r ω i ∧ D.price r ω i ≤ y i + 2 * ε := by
    obtain ⟨ha, hb⟩ := marginal_prefixes r i
    have ha' := abs_le.mp (hv ω hw _ ha)
    have hb' := abs_le.mp (hv ω hw _ hb)
    simp only [y, price, greedyOn]
    constructor <;> linarith only [ha'.1, ha'.2, hb'.1, hb'.2]
  apply (D.expected_gap_le_ranges r hr (fun i => y i - 2 * ε) (fun i => y i + 2 * ε) hb).trans
  calc
    _ ≤ ∑ _i : α, ε := by
      refine sum_le_sum fun i _ => ?_
      have hm := mul_nonneg (sq_nonneg (2 * D.mean i - 1)) hε
      linarith only [hm]
    _ = _ := by simp [nsmul_eq_mul]

end Model

end
end SFM.Posterior
