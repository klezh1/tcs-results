module

public import SFM.BucketProgram
import Mathlib.Tactic.FieldSimp

/-!
# A single calibration trial for the absolute pilot

The assignment and the inspected bucket are independent and uniform.
Good heavy labels have distinct buckets. The expected number of losses
is bounded by the displacement of the greedy base and the mass colliding
with a fixed label. Each inspected total takes two prefix queries.
-/

@[expose] public section

namespace SFM.Bucket

open Finset Greedy SignBase SampleGrid SampleGrid.Program

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {m L : ℕ}
variable {f : Finset α → ℝ} {y : α → ℝ} {D b : ℝ}

/-- The upper and lower ends of a whole bucket. -/
def groupRead (B : α → Fin m) (k : Fin m) : Program α ℝ :=
  .ask (univ.filter fun j => B j ≤ k) fun u =>
  .ask (univ.filter fun j => B j < k) fun l => .done (u - l)

theorem mean_groupRead (r : α ↪ ℕ) (f : Finset α → ℝ)
    (B : α → Fin m) (k : Fin m) (g : ℝ → ℝ) :
    mean f g (groupRead B k) = g (∑ i ∈ group B k, prices r f B i) := by
  let P := univ.filter fun i => B i < k
  let Q := univ.filter fun i => B i ≤ k
  have hle {i j} (h : refineRank r B j < refineRank r B i) : B j ≤ B i :=
    Prod.Lex.monotone_fst _ _ h.le
  have hp : ∑ i ∈ P, prices r f B i = f P - f ∅ :=
    greedyOn_prefix _ _ fun _ hi _ hj =>
      mem_filter.mpr ⟨mem_univ _, (hle hj).trans_lt (mem_filter.mp hi).2⟩
  have hq : ∑ i ∈ Q, prices r f B i = f Q - f ∅ :=
    greedyOn_prefix _ _ fun _ hi _ hj =>
      mem_filter.mpr ⟨mem_univ _, (hle hj).trans (mem_filter.mp hi).2⟩
  have hs : P ⊆ Q := fun _ hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.le⟩
  have he : group B k = Q \ P := by
    ext i
    simp only [mem_group, mem_sdiff, Q, P, mem_filter, mem_univ, true_and, not_lt]
    exact le_antisymm_iff
  rw [he, sum_sdiff_eq_sub hs, hp, hq, sub_sub_sub_cancel_right]
  rfl

/-- The observed trial value is `m` times the absolute bucket sum. -/
def trial (α : Type*) [Fintype α] [DecidableEq α] (m : ℕ) : Program α ℝ :=
  uniform 0 fun B : α → Fin m =>
    uniform 0 fun k : Fin m => bind (fun x => .done (m * |x|)) (groupRead B k)

theorem mean_trial [NeZero m] (r : α ↪ ℕ) (f : Finset α → ℝ) (g : ℝ → ℝ) :
    mean f g (trial α m) =
      avg fun B : α → Fin m => avg fun k => g (m * |∑ i ∈ group B k, prices r f B i|) := by
  simp only [trial, mean_uniform, mean_bind, mean_groupRead r, mean]

theorem Valid.trial_mean [NeZero m] (h : Valid f y D) (r : α ↪ ℕ) :
    mean f id (trial α m) ≤ budget y D := by
  rw [mean_trial r]
  refine le_trans ?_ (avg_const (Ω := α → Fin m) (budget y D)).le
  apply avg_mono
  intro B
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [avg, Fintype.card_fin]
  simp only [id_eq, ← mul_sum, mul_div_cancel_left₀ _ hm.ne']
  calc
    _ ≤ ∑ k, ∑ i ∈ group B k, |prices r f B i| :=
      sum_le_sum fun k _ => abs_sum_le_sum_abs _ _
    _ = ∑ i, |prices r f B i| := by
      simp only [group, sum_filter]
      rw [sum_comm]
      simp
    _ ≤ _ := h.norm_le (h.prices_base r B)

/-- Heavy labels passing the displacement and collision tests simultaneously. -/
def good (T : Finset α) (y v : α → ℝ) (b : ℝ) (B : α → Fin m) : Finset α :=
  T.filter fun i => |v i - y i| ≤ b / 4 ∧ other v B i ≤ b / 4

theorem good_distinct {T : Finset α} {v : α → ℝ} {B : α → Fin m}
    (hb : 0 < b) (hy : ∀ i ∈ T, b ≤ |y i|) :
    Set.InjOn B ↑(good T y v b B) := by
  intro i hi j hj he
  obtain ⟨_, _, hoi⟩ := mem_filter.mp hi
  obtain ⟨hjt, hdj, _⟩ := mem_filter.mp hj
  by_contra hij
  have hjv : |v j| ≤ other v B i := by
    rw [other, ← sum_filter]
    refine single_le_sum (f := fun a => |v a|) (fun _ _ => abs_nonneg _) ?_
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm hij, mem_univ _⟩, he.symm⟩
  rw [abs_sub_comm] at hdj
  linarith only [hjv, hoi, hdj, hy j hjt, abs_sub_abs_le_abs_sub (y j) (v j), hb]

theorem Valid.loss_count (h : Valid f y D) (r : α ↪ ℕ) (T : Finset α)
    (B : α → Fin m) (b : ℝ) :
    ((T.card : ℝ) - (good T y (prices r f B) b B).card) * (b / 4) ≤
      2 * D + ∑ i ∈ T, other (prices r f B) B i := by
  let v := prices r f B
  let G := good T y v b B
  have he : (∑ i ∈ T, (1 - if i ∈ G then (1 : ℝ) else 0)) = (T.card : ℝ) - G.card := by
    have hsub : G ⊆ T := filter_subset _ _
    rw [sum_sub_distrib, sum_ite_mem, inter_eq_right.mpr hsub]
    simp
  change ((T.card : ℝ) - G.card) * _ ≤ _
  rw [← he, sum_mul]
  calc
    _ ≤ ∑ i ∈ T, (|v i - y i| + other v B i) := by
      apply sum_le_sum
      intro i hi
      by_cases hg : i ∈ G
      · rw [ite_eq_left hg, sub_self, zero_mul]
        exact add_nonneg (abs_nonneg _) (other_nonneg _ _ _)
      · rw [ite_eq_right hg, sub_zero, one_mul]
        by_cases hd : |v i - y i| ≤ b / 4
        · have ho : b / 4 ≤ other v B i :=
            le_of_not_ge fun ho => hg (mem_filter.mpr ⟨hi, hd, ho⟩)
          exact ho.trans (le_add_of_nonneg_left (abs_nonneg _))
        · exact (le_of_not_ge hd).trans (le_add_of_nonneg_right (other_nonneg _ _ _))
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add ((sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans
        (h.distance (h.prices_base r B) h.base)) le_rfl

theorem Valid.expected_good [NeZero m] (h : Valid f y D) (r : α ↪ ℕ) (T : Finset α)
    (hb : 0 < b) (hd : 2 * D ≤ T.card * (b / 32))
    (hc : 2 * budget y D / m ≤ b / 32) :
    3 * (T.card : ℝ) / 4 ≤
      avg fun B : α → Fin m => ((good T y (prices r f B) b B).card : ℝ) := by
  have ha := avg_mono fun B : α → Fin m => h.loss_count r T B b
  rw [avg_mul, avg_sub, avg_const, avg_add, avg_const, avg_sum] at ha
  have hsum : (∑ i ∈ T, avg (fun B : α → Fin m => other (prices r f B) B i)) ≤
      T.card * (b / 32) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ => (h.other_bound r i).trans hc
  apply le_of_mul_le_mul_right _ hb
  linarith only [ha, hsum, hd]

def successes (r : α ↪ ℕ) (f : Finset α → ℝ) (B : α → Fin m) (threshold : ℝ) :
    Finset (Fin m) :=
  univ.filter fun k => threshold ≤ m * |∑ i ∈ group B k, prices r f B i|

theorem good_count {T : Finset α} {B : α → Fin m}
    (r : α ↪ ℕ) (f : Finset α → ℝ) (hb : 0 < b) (hy : ∀ i ∈ T, b ≤ |y i|)
    {a : ℝ} (ha : a ≤ m * (b / 2)) :
    (good T y (prices r f B) b B).card ≤ (successes r f B a).card := by
  rw [← card_image_of_injOn (good_distinct hb hy)]
  apply card_le_card
  intro k hk
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
  obtain ⟨hi, hd, ho⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨mem_univ _, ha.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  exact isolated_sum (hy i hi) hd ho (fun _ hj => mem_group.mp hj) (mem_group.mpr rfl)

theorem trial_probability [NeZero m] (r : α ↪ ℕ) (f : Finset α → ℝ) (a : ℝ) :
    mean f (fun x => if a ≤ x then 1 else 0) (trial α m) * m =
      avg fun B : α → Fin m => ((successes r f B a).card : ℝ) := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [mean_trial r, ← avg_mul]
  congr 1
  funext B
  rw [avg, Fintype.card_fin, div_mul_cancel₀ _ hm.ne', ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one]
  rfl

/-- For a dyadic group with sufficiently much mass, one trial succeeds with
the probability used in the calibration argument. -/
theorem Valid.trial_success [NeZero m] (h : Valid f y D) (r : α ↪ ℕ)
    {T : Finset α} (hb : 0 < b) (hy : ∀ i ∈ T, b ≤ |y i|) (hL : 0 < L)
    (hm : m = 128 * L * T.card) (hsmall : 64 * L * D ≤ ∑ i, |y i|)
    (hmass : (∑ i, |y i|) ≤ L * (T.card : ℝ) * b) :
    (3 : ℝ) / (512 * L) ≤
      mean f (fun x => if 64 * (∑ i, |y i|) ≤ x then 1 else 0) (trial α m) := by
  have hm' : (m : ℝ) = 128 * L * T.card := by exact_mod_cast hm
  have hmp : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hd : 2 * D ≤ T.card * (b / 32) := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [hsmall, hmass]
  have hc : 2 * budget y D / m ≤ b / 32 := by
    rw [div_le_iff₀ hmp, hm', budget]
    have hx : D ≤ L * D :=
      le_mul_of_one_le_left h.width_nonneg (Nat.one_le_cast.mpr hL)
    linarith only [hx, hsmall, hmass, h.width_nonneg]
  have ha : 64 * (∑ i, |y i|) ≤ m * (b / 2) := by rw [hm']; linarith only [hmass]
  apply le_of_mul_le_mul_right _ hmp
  rw [trial_probability r]
  refine le_trans ?_ ((h.expected_good r T hb hd hc).trans (avg_mono fun B =>
    Nat.cast_le.mpr (good_count (B := B) r f hb hy ha)))
  rw [hm']
  field_simp
  linarith only

/-- A rank block producing the required heavy labels always exists. The
ranks go from one through the number of labels, so a strict upper limit on
that number makes the last dyadic interval inclusive of the last rank. -/
theorem dyadic_heavy (y : α → ℝ) (hY : 0 < ∑ i, |y i|)
    (hL : 0 < L) (hsize : Fintype.card α < 2 ^ L) :
    ∃ (j : ℕ) (T : Finset α) (b : ℝ), j < L ∧ T.card = 2 ^ j ∧ 0 < b ∧
      (∀ i ∈ T, b ≤ |y i|) ∧ (∑ i, |y i|) ≤ L * (T.card : ℝ) * b := by
  obtain ⟨p, hp⟩ := exists_sorted fun i => |y i|
  let Y := ∑ i, |y i|
  let U (j : ℕ) := univ.filter fun i => (p i).val + 1 < 2 ^ j
  let W (j : ℕ) := U (j + 1) \ U j
  have hyl : 0 < Y / L := div_pos hY (Nat.cast_pos.mpr hL)
  have hsub (j : ℕ) : U j ⊆ U (j + 1) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp hi).2.trans_le (pow_le_pow_right₀ (by decide) (Nat.le_succ j))⟩
  have hstart : U 0 = ∅ := by ext i; simp [U]
  have hend : U L = univ := by
    apply filter_eq_self.mpr
    exact fun i _ => Nat.lt_of_le_of_lt (p i).isLt hsize
  have hdiff : ∑ j ∈ range L, (∑ i ∈ W j, |y i|) = Y := by
    simp only [W, sum_sdiff_eq_sub (hsub _)]
    rw [sum_range_sub (fun k => ∑ i ∈ U k, |y i|) L, hstart, hend, sum_empty, sub_zero]
  have hex : ∃ j ∈ range L, Y / L ≤ (∑ i ∈ W j, |y i|) := by
    by_contra! hn
    have hs := sum_lt_sum_of_nonempty (s := range L) (g := fun _ => Y / L)
      ⟨0, mem_range.mpr hL⟩ hn
    rw [hdiff, sum_const, card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr hL).ne'] at hs
    exact lt_irrefl _ hs
  obtain ⟨j, hj, hmass⟩ := hex
  let u := 2 ^ j
  have hw (i : α) (hi : i ∈ W j) : u ≤ (p i).val + 1 ∧ (p i).val + 1 < u * 2 := by
    obtain ⟨he, hn⟩ := mem_sdiff.mp hi
    exact ⟨le_of_not_gt fun h => hn (mem_filter.mpr ⟨mem_univ _, h⟩),
      (mem_filter.mp he).2.trans_eq (pow_succ _ _)⟩
  have hc : (W j).card ≤ u := by
    rw [← card_range u]
    refine card_le_card_of_injOn (fun i => (p i).val + 1 - u) ?_ ?_
    · intro i hi
      have := hw i hi
      change (p i).val + 1 - u ∈ range u
      rw [mem_range]
      omega
    · intro i hi k hk he
      have hi' := hw i hi
      have hk' := hw k hk
      change (p i).val + 1 - u = (p k).val + 1 - u at he
      apply p.injective
      apply Fin.ext
      omega
  have hn : (W j).Nonempty := by
    by_contra! h
    rw [h, sum_empty] at hmass
    exact hyl.not_ge hmass
  obtain ⟨i, hi, hmax⟩ := exists_max_image (W j) (fun i => |y i|) hn
  have hu : u ≤ Fintype.card α := (hw i hi).1.trans (p i).isLt
  let T := univ.filter fun k => (p k).val < u
  have ht : T.card = u := by
    rw [← card_range u]
    refine card_bij (fun a _ => (p a).val) ?_ ?_ ?_
    · exact fun _ ha => mem_range.mpr (mem_filter.mp ha).2
    · exact fun _ _ _ _ e => p.injective (Fin.ext e)
    · intro a ha
      have hlt := mem_range.mp ha
      let q : Fin (Fintype.card α) := ⟨a, hlt.trans_le hu⟩
      refine ⟨p.symm q, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;>
        simp [q, hlt]
  have he : Y / L ≤ u * |y i| := by
    refine hmass.trans ((sum_le_card_nsmul _ _ _ hmax).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (abs_nonneg _)
  have hb : 0 < |y i| := by
    by_contra! h
    exact hyl.not_ge (he.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h))
  refine ⟨j, T, |y i|, mem_range.mp hj, ht, hb, ?_, ?_⟩
  · intro k hk
    have hle : p k ≤ p i := Nat.le_of_lt_succ ((mem_filter.mp hk).2.trans_le (hw i hi).1)
    rcases hle.eq_or_lt with heq | hlt
    · rw [p.injective heq]
    · exact hp k i hlt
  · rw [ht, mul_assoc]
    exact (div_le_iff₀' (Nat.cast_pos.mpr hL)).mp he

/-- The good dyadic rank is present among the tested trials. It depends on
the unknown prices, but the list of trials itself is public. -/
theorem Valid.some_trial (h : Valid f y D) (r : α ↪ ℕ) (hY : 0 < ∑ i, |y i|)
    (hL : 0 < L) (hsize : Fintype.card α < 2 ^ L)
    (hsmall : 64 * L * D ≤ ∑ i, |y i|) :
    ∃ j < L, (3 : ℝ) / (512 * L) ≤
      mean f (fun x => if 64 * (∑ i, |y i|) ≤ x then 1 else 0)
        (trial α (128 * L * 2 ^ j)) := by
  obtain ⟨j, T, b, hj, ht, hb, hy, hmass⟩ := dyadic_heavy y hY hL hsize
  have : NeZero (128 * L * 2 ^ j) := ⟨by positivity⟩
  exact ⟨j, hj, h.trial_success r hb hy hL (by rw [ht]) hsmall hmass⟩

end

end SFM.Bucket
