module

public import SFM.Discrete.Defs

/-!
# Approximation in the discrete width comparison

For any base the sum of the slacks on singletons is fixed. This bounds the
distance between two maximizing bases and hence gives a global Lipschitz
constant for the centered width. A common floor grid approximates the target
and all fields while preserving the required integer comparison.
-/

@[expose] public section

namespace SFM.Discrete

open Finset Widths Greedy

variable {α ι : Type*} [Fintype α]

section Width

variable [DecidableEq α] {f : Finset α → ℝ}

private theorem width_diff_le (hf : IsSubmodular f) (he : f ∅ = 0)
    (q x y : α → ℝ) {ε : ℝ} (hxy : ∀ i, |x i - y i| ≤ ε) :
    centeredWidth f q x - centeredWidth f q y ≤
      (2 * ((∑ i, f {i}) - f univ)) * ε := by
  obtain ⟨p, hp, hpx⟩ := (lovasz_isGreatest_base hf he (q + x)).1
  obtain ⟨r, hr, hrx⟩ := (lovasz_isGreatest_base hf he (q - x)).1
  have hprice (i : α) : |p i - r i| ≤ (f {i} - p i) + (f {i} - r i) := by
    have hp' : p i ≤ f {i} := by simpa using hp.1 {i}
    have hr' : r i ≤ f {i} := by simpa using hr.1 {i}
    rw [abs_le]
    constructor <;> linarith only [hp', hr']
  have hsum : (∑ i, (x i - y i) * (p i - r i)) ≤
      (2 * ((∑ i, f {i}) - f univ)) * ε := by
    calc
      _ ≤ ∑ i, ((f {i} - p i) + (f {i} - r i)) * ε := by
        apply sum_le_sum
        intro i _
        apply (le_abs_self _).trans
        rw [abs_mul, mul_comm]
        exact mul_le_mul (hprice i) (hxy i) (abs_nonneg _) ((abs_nonneg _).trans (hprice i))
      _ = _ := by
        rw [← sum_mul, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hp.2, hr.2, two_mul]
  have hpy := dot_le_lovasz hp (q + y)
  have hry := dot_le_lovasz hr (q - y)
  unfold centeredWidth
  rw [hpx, hrx]
  simp only [Pi.add_apply, Pi.sub_apply, add_mul, mul_sub, sub_mul, sum_add_distrib,
    sum_sub_distrib] at hpy hry hsum ⊢
  linarith only [hpy, hry, hsum]

/-- A single Lipschitz bound works at every perturbation, even on tied scores. -/
theorem width_lipschitz (hf : IsSubmodular f) (he : f ∅ = 0) (q : α → ℝ) :
    ∃ L : ℝ, UniformLipschitz (centeredWidth f q) L := by
  refine ⟨2 * ((∑ i, f {i}) - f univ), ?_, ?_⟩
  · simpa using width_diff_le hf he q 0 0 (ε := 1) (by simp)
  · intro x y ε _ hxy
    exact abs_sub_le_iff.mpr ⟨width_diff_le hf he q x y hxy,
      width_diff_le hf he q y x fun i => (abs_sub_comm _ _).trans_le (hxy i)⟩

end Width

/-! ### Simultaneous approximation by a common grid -/

private theorem exists_mesh (x : α → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε ∧ ∀ i j, x i ≠ x j → 2 * ρ ≤ |x i - x j| := by
  let G := (univ : Finset (α × α)).image fun p => |x p.1 - x p.2| / 2
  let T := (insert ε G).filter (0 < ·)
  have hεT : ε ∈ T := mem_filter.mpr ⟨mem_insert_self _ _, hε⟩
  have hT : T.Nonempty := ⟨ε, hεT⟩
  refine ⟨T.min' hT, (mem_filter.mp (min'_mem T hT)).2, min'_le T ε hεT, ?_⟩
  intro i j hij
  have hmem : |x i - x j| / 2 ∈ T :=
    mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_univ (i, j))),
      half_pos (abs_pos.mpr (sub_ne_zero.mpr hij))⟩
  rw [mul_comm]
  exact (le_div_iff₀ two_pos).mp (min'_le T _ hmem)

private theorem floor_error {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    0 ≤ s - ρ * (⌊s / ρ⌋ : ℝ) ∧ s - ρ * (⌊s / ρ⌋ : ℝ) ≤ ρ := by
  have hlo := mul_le_mul_of_nonneg_left (Int.floor_le (s / ρ)) hρ.le
  have hhi := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (s / ρ)) hρ
  rw [mul_div_cancel₀ _ hρ.ne'] at hlo hhi
  exact ⟨sub_nonneg.mpr hlo, by linarith only [hhi]⟩

/-- Floor errors have the same sign, so distances change by at most one mesh. -/
private theorem floor_distance {ρ : ℝ} (hρ : 0 < ρ) (s t : ℝ) :
    abs (|s - t| - ρ * (|⌊s / ρ⌋ - ⌊t / ρ⌋| : ℤ)) ≤ ρ := by
  obtain ⟨hs, hs'⟩ := floor_error hρ s
  obtain ⟨ht, ht'⟩ := floor_error hρ t
  have h : |(s - t) - (ρ * (⌊s / ρ⌋ : ℝ) - ρ * (⌊t / ρ⌋ : ℝ))| ≤ ρ := by
    rw [abs_le]
    constructor <;> linarith only [hs, hs', ht, ht']
  simpa only [Int.cast_abs, Int.cast_sub, ← mul_sub, abs_mul, abs_of_pos hρ] using
    (abs_abs_sub_abs_le_abs_sub _ _).trans h

/-- Round all scores on one grid. Equal target scores stay equal. For every
other pair, one witnessing field has at least two meshes of slack, enough to
pay for both rounding errors. -/
theorem approximate [Fintype ι] (x : α → ℝ) (v : ι → α → ℝ)
    (hgap : ∀ i j, ∃ a, 2 * |x i - x j| ≤ |v a i - v a j|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ) (d : α → ℤ) (W : ι → α → ℤ), 0 < ρ ∧ Dominates d W ∧
      (∀ i, |x i - ρ * (d i : ℝ)| ≤ ε) ∧ (∀ a i, |v a i - ρ * (W a i : ℝ)| ≤ ε) := by
  obtain ⟨ρ, hρ, hρε, hmesh⟩ := exists_mesh x hε
  have herr (s : ℝ) : |s - ρ * (⌊s / ρ⌋ : ℝ)| ≤ ε := by
    obtain ⟨hlo, hhi⟩ := floor_error hρ s
    rw [abs_of_nonneg hlo]
    exact hhi.trans hρε
  refine ⟨ρ, fun i => ⌊x i / ρ⌋, fun a i => ⌊v a i / ρ⌋, hρ, ?_,
    fun i => herr (x i), fun a i => herr (v a i)⟩
  intro i j
  obtain ⟨a, ha⟩ := hgap i j
  refine le_trans ?_ (single_le_sum
    (fun b _ => sq_nonneg (⌊v b i / ρ⌋ - ⌊v b j / ρ⌋)) (mem_univ a))
  apply sq_le_sq.mpr
  by_cases hij : x i = x j
  · simp [hij]
  apply (Int.cast_le (R := ℝ)).mp
  apply le_of_mul_le_mul_left _ hρ
  have hx := (abs_sub_le_iff.mp (floor_distance hρ (x i) (x j))).2
  have hv := (abs_sub_le_iff.mp (floor_distance hρ (v a i) (v a j))).1
  linarith only [hx, hv, ha, hmesh i j hij]

end SFM.Discrete
