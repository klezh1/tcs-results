module

public import SFM.Discrete.Defs
public import SFM.Discrete.Approximation
public import SFM.Discrete.Boxes
public import SFM.Discrete.Curvature
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Averaging the centered width over integer translations

Both sums use the cardinality of the inner cube as denominator. Thus a
comparison of unnormalized sums of curvatures passes directly to the time
and space differences of the averages. Choose the two cubes first, with
volume ratio at most two. Increasing the scale then makes every translation
small, uniformly in the time and space coordinates.
-/

@[expose] public section

namespace SFM.Discrete

open Finset Widths Lovasz

noncomputable section

variable {α ι : Type*}

/-- Translate a real vector by an integer vector at mesh size `p`. -/
def translatedScore (p : ℝ) (s : α → ℝ) (x : α → ℤ) : α → ℝ :=
  fun i => s i + p * (x i : ℝ)

section Translation

variable [Fintype α] [DecidableEq α] {f : Finset α → ℝ}

private theorem translated_lattice (hf : IsSubmodular f) (he : f ∅ = 0)
    (q s : α → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Lattice (fun x => centeredWidth f q (translatedScore p s x)) := by
  have hm (i : α) : Monotone (fun k : ℤ => s i + p * (k : ℝ)) :=
    fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left (Int.cast_le.mpr h) hp) _
  intro x y
  have hs : translatedScore p s (x ⊔ y) = translatedScore p s x ⊔ translatedScore p s y :=
    funext fun i => (hm i).map_sup (x i) (y i)
  have hi : translatedScore p s (x ⊓ y) = translatedScore p s x ⊓ translatedScore p s y :=
    funext fun i => (hm i).map_inf (x i) (y i)
  simp only [hs, hi]
  exact width_lattice_submodular hf he q _ _

private theorem translated_invariant (he : f ∅ = 0) (q s : α → ℝ) (p : ℝ) :
    Invariant (fun x => centeredWidth f q (translatedScore p s x)) := by
  intro x c
  have ht : translatedScore p s (fun i => x i + c) =
      fun i => translatedScore p s x i + p * (c : ℝ) := by
    funext i
    simp only [translatedScore, Int.cast_add, mul_add, add_assoc]
  simp only [ht]
  exact width_translate he q _ _

/-- Sum over radius `r`, normalized by the cube of radius `b` in both uses. -/
def boxAverage (K : (α → ℝ) → ℝ) (p : ℝ) (b r : ℕ) (s : α → ℝ) : ℝ :=
  (∑ x ∈ cube α r, K (translatedScore p s x)) / ((cube α b).card : ℝ)

private theorem boxAverage_bounds {K : (α → ℝ) → ℝ} (hn : ∀ s, 0 ≤ K s)
    {L p ε : ℝ} (hL : UniformLipschitz K L) (hp : 0 ≤ p) (hε : 0 < ε)
    {b c : ℕ} (hb : 0 < ((cube α b).card : ℝ))
    (hvol : ((cube α (b + c)).card : ℝ) ≤ 2 * ((cube α b).card : ℝ))
    (herr : L * (p * ((b + c : ℕ) : ℝ)) ≤ ε) (s : α → ℝ) :
    0 ≤ boxAverage K p b b s ∧ 0 ≤ boxAverage K p b (b + c) s ∧
      K s - ε ≤ boxAverage K p b b s ∧ boxAverage K p b b s ≤ K s + ε ∧
      boxAverage K p b (b + c) s ≤ 2 * (K s + ε) := by
  have hclose {r : ℕ} (hr : r ≤ b + c) (x : α → ℤ) (hx : x ∈ cube α r) :
      |K (translatedScore p s x) - K s| ≤ ε := by
    refine (hL.2 _ _ _ (mul_nonneg hp (Nat.cast_nonneg _)) ?_).trans herr
    intro i
    rw [translatedScore, add_sub_cancel_left, abs_mul, abs_of_nonneg hp]
    apply mul_le_mul_of_nonneg_left _ hp
    have hi := (mem_span.mp (mem_cube.mp hx i)).trans (Int.ofNat_le.mpr hr)
    exact_mod_cast hi
  have hnn (r : ℕ) : 0 ≤ boxAverage K p b r s :=
    div_nonneg (sum_nonneg fun _ _ => hn _) hb.le
  have hub {r : ℕ} (hr : r ≤ b + c) :
      (∑ x ∈ cube α r, K (translatedScore p s x)) ≤ ((cube α r).card : ℝ) * (K s + ε) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx =>
      sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hclose hr x hx)).1
  refine ⟨hnn _, hnn _, (le_div_iff₀' hb).mpr ?_, (div_le_iff₀' hb).mpr
    (hub (Nat.le_add_right _ _)), (div_le_iff₀' hb).mpr ?_⟩
  · rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun x hx =>
      sub_le_comm.mp (abs_sub_le_iff.mp (hclose (Nat.le_add_right _ _) x hx)).2
  · refine (hub le_rfl).trans ?_
    rw [← mul_assoc, mul_comm _ (2 : ℝ)]
    exact mul_le_mul_of_nonneg_right hvol (add_nonneg (hn s) hε.le)

end Translation

/-- The mesh can be chosen after fixing both cubes and the accuracy. -/
private theorem exists_scale {N : ℕ} (hN : 0 < N) (M : ℕ) (L ρ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 2 * N ≤ R ∧ L * (ρ / ((N : ℝ) * R) * M) ≤ ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (L * (ρ * M) / ε)
  let R := max (2 * N) k
  have hR : 2 * N ≤ R := le_max_left _ _
  have hRpos : 0 < R := (Nat.mul_pos (by decide) hN).trans_le hR
  have hv : 0 < (N : ℝ) * R := mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hRpos)
  have hbound : (k : ℝ) ≤ (N : ℝ) * R :=
    (Nat.cast_le.mpr (le_max_right (2 * N) k)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hN))
  refine ⟨R, hR, ?_⟩
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hv]
  exact ((div_lt_iff₀' hε).mp hk).le.trans (mul_le_mul_of_nonneg_left hbound hε.le)

private theorem diff_sum_div {β : Type*} (S : Finset β) (m : ℝ) (u v w : β → ℝ) :
    (∑ x ∈ S, u x) / m + (∑ x ∈ S, v x) / m - 2 * ((∑ x ∈ S, w x) / m) =
      (∑ x ∈ S, (u x + v x - 2 * w x)) / m := by
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_div_assoc, ← add_div, ← sub_div]

variable [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] {f : Finset α → ℝ}

/-- At a fixed score, a time step translates the label vector by `d` and a
spatial step translates it by the corresponding field. Both use the same mesh. -/
private theorem boxAverage_differences (hf : IsSubmodular f) (he : f ∅ = 0)
    (q : α → ℝ) (d : α → ℤ) (W : ι → α → ℤ) {ρ : ℝ} (hρ : 0 < ρ) (R : ℕ)
    {b c : ℕ} (hb : 0 < ((cube α b).card : ℝ))
    (hcurv : ∀ h, Lattice h → Invariant h → (∑ x ∈ cube α b, central h x d) ≤
      ∑ a, ∑ x ∈ cube α (b + c), central h x (W a)) :
    let p := ρ / ((Fintype.card ι : ℝ) * R)
    let A := fun r t z => boxAverage (centeredWidth f q) p b r (score ρ R d W t z)
    ∀ t z, timeDiff (A b) t z ≤ laplace (A (b + c)) t z := by
  intro p A t z
  have hp : 0 ≤ p := div_nonneg hρ.le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have ht (u : ℤ) (x : α → ℤ) :
      translatedScore p (score ρ R d W (u + 1) z) x =
        translatedScore p (score ρ R d W u z) (x + d) := by
    funext i
    simp only [translatedScore, score, p, Pi.add_apply, Int.cast_add, Int.cast_one]
    ring
  have htm (x : α → ℤ) :
      translatedScore p (score ρ R d W (t - 1) z) x =
        translatedScore p (score ρ R d W t z) (x - d) := by
    simpa only [sub_add_cancel] using (ht (t - 1) (x - d)).symm
  have hz (a : ι) (y : ι → ℤ) (x : α → ℤ) :
      translatedScore p (score ρ R d W t (y + unitVec a)) x =
        translatedScore p (score ρ R d W t y) (x + W a) := by
    funext i
    have hu : (∑ j, (unitVec a j : ℝ) * (W j i : ℝ)) = (W a i : ℝ) := by
      simp [unitVec, ite_mul]
    simp only [translatedScore, score, p, Pi.add_apply, Int.cast_add, add_mul,
      sum_add_distrib, hu]
    ring
  have hzm (a : ι) (x : α → ℤ) :
      translatedScore p (score ρ R d W t (z - unitVec a)) x =
        translatedScore p (score ρ R d W t z) (x - W a) := by
    simpa only [sub_add_cancel] using (hz a (z - unitVec a) (x - W a)).symm
  have hc := hcurv _ (translated_lattice hf he q (score ρ R d W t z) hp)
    (translated_invariant he q _ _)
  simp only [timeDiff, laplace, central, A, boxAverage, ht, htm, hz, hzm, diff_sum_div,
    ← sum_div]
  exact div_le_div_of_nonneg_right hc hb.le

variable [Nonempty ι]

/-- For any accuracy, the two finite averages satisfy the pointwise comparison
of differences everywhere. The padding is chosen before the cube radius and
the mesh size, so the same estimates hold at every lattice point. -/
theorem averaged (hf : IsSubmodular f) (he : f ∅ = 0) (q : α → ℝ)
    (d : α → ℤ) (W : ι → α → ℤ) (hd : Dominates d W) (ρ : ℝ) (hρ : 0 < ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℕ) (F G : ℤ → (ι → ℤ) → ℝ), 2 * Fintype.card ι ≤ R ∧
      (∀ t z, timeDiff F t z ≤ laplace G t z) ∧
      (∀ t z, 0 ≤ F t z ∧ 0 ≤ G t z ∧
        centeredWidth f q (score ρ R d W t z) - ε ≤ F t z ∧
        F t z ≤ centeredWidth f q (score ρ R d W t z) + ε ∧
        G t z ≤ 2 * (centeredWidth f q (score ρ R d W t z) + ε)) := by
  obtain ⟨c, hc⟩ := curvature_bound d W hd
  obtain ⟨b, hvol⟩ := exists_padding α c
  have hb := cube_card_pos α b
  obtain ⟨L, hL⟩ := width_lipschitz hf he q
  obtain ⟨R, hR, herr⟩ := exists_scale (Fintype.card_pos (α := ι)) (b + c) L ρ hε
  let p := ρ / ((Fintype.card ι : ℝ) * R)
  have hp : 0 ≤ p := div_nonneg hρ.le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  let A := fun r t z => boxAverage (centeredWidth f q) p b r (score ρ R d W t z)
  refine ⟨R, A b, A (b + c), hR, ?_, ?_⟩
  · exact boxAverage_differences hf he q d W hρ R hb (hc b)
  · exact fun t z => boxAverage_bounds (width_nonneg hf he q) hL hp hε hb hvol herr
      (score ρ R d W t z)

end

end SFM.Discrete
