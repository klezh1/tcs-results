module

public import SFM.Discrete.Average
public import SFM.Discrete.Endpoint
public import SFM.Discrete.Upper

/-!
# Unconditional discrete comparison at a prescribed center

For `N` measured fields, an inverse loss of `128 C N³` suffices to compare
the centered width of any admissible perturbation with the average measured
width. The proof uses finite lattice sums, arbitrary real accuracy and the
Lovász support formula. It uses no analytic interpolation assumption.
-/

@[expose] public section

namespace SFM.Discrete

open Finset Widths Lovasz

variable {α ι : Type*} [Fintype α] [DecidableEq α]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {f : Finset α → ℝ}

/-- Exact comparison for integer directions on an arbitrary positive mesh. -/
theorem integer_comparison (hf : IsSubmodular f) (he : f ∅ = 0) (q y : α → ℝ)
    (d : α → ℤ) (W : ι → α → ℤ) (hd : Dominates d W) (ρ : ℝ) (hρ : 0 < ρ)
    (hy : ∀ i, ρ * (d i : ℝ) = 64 * (Fintype.card ι : ℝ) ^ 3 * y i) :
    centeredWidth f q y ≤
      (∑ a, centeredWidth f q (fun i => ρ * (W a i : ℝ))) / (Fintype.card ι : ℝ) := by
  let B := (∑ a, centeredWidth f q (fun i => ρ * (W a i : ℝ))) / (Fintype.card ι : ℝ)
  have hB : 0 ≤ B := div_nonneg
    (sum_nonneg fun _ _ => width_nonneg hf he _ _) (Nat.cast_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨R, F, G, hR, hdiff, hFG⟩ := averaged hf he q d W hd ρ hρ (half_pos hε)
  have hlo := integrated_lower hf he q y ρ d W hy hR
  have hhi := integrated_upper R F G (fun t z => centeredWidth f q (score ρ R d W t z))
    (half_pos hε).le hB hdiff hFG (fun _ hz => zero_slice hf he q ρ d W hR hz)
  have hmass : 0 < ((cube ι R).card : ℝ) * (2 * (speed ι : ℝ)) :=
    mul_pos (cube_card_pos ι R) (mul_pos two_pos (Nat.cast_pos.mpr (speed_pos ι)))
  have h := le_of_mul_le_mul_left (hlo.trans hhi) hmass
  change centeredWidth f q y ≤ B + ε
  linarith only [h, hB, hε]

/-- Round the target and all fields simultaneously. No uniform separation
of unequal scores is required across instances. -/
theorem comparison_of_gap (hf : IsSubmodular f) (he : f ∅ = 0) (q u : α → ℝ)
    (v : ι → α → ℝ)
    (hgap : ∀ i j, ∃ a, 128 * (Fintype.card ι : ℝ) ^ 3 * |u i - u j| ≤ |v a i - v a j|) :
    centeredWidth f q u ≤ (∑ a, centeredWidth f q (v a)) / (Fintype.card ι : ℝ) := by
  let N := (Fintype.card ι : ℝ)
  let c := 64 * N ^ 3
  let x := fun i => c * u i
  have hN : 1 ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hc : 1 ≤ c := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hN)
  have hcp : 0 < c := zero_lt_one.trans_le hc
  have hx (i j : α) : ∃ a, 2 * |x i - x j| ≤ |v a i - v a j| := by
    obtain ⟨a, ha⟩ := hgap i j
    refine ⟨a, ?_⟩
    unfold x
    rw [← mul_sub, abs_mul, abs_of_pos hcp]
    unfold c N
    linarith only [ha]
  obtain ⟨L, hL, hlip⟩ := width_lipschitz hf he q
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (2 * L + 1)
  have hden : 0 < 2 * L + 1 := by linarith only [hL]
  have hδ : 0 < δ := div_pos hε hden
  have herr : 2 * L * δ ≤ ε :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (mul_div_cancel₀ ε hden.ne')
  obtain ⟨ρ, d, W, hρ, hd, hdclose, hwclose⟩ := approximate x v hx hδ
  let y := fun i => ρ * (d i : ℝ) / c
  let w := fun a i => ρ * (W a i : ℝ)
  have hy (i : α) : ρ * (d i : ℝ) = c * y i := (mul_div_cancel₀ _ hcp.ne').symm
  have hxy (i : α) : |u i - y i| ≤ δ := by
    have hh := hdclose i
    unfold x at hh
    rw [hy i, ← mul_sub, abs_mul, abs_of_pos hcp] at hh
    exact (le_mul_of_one_le_left (abs_nonneg _) hc).trans hh
  have hleft := (abs_le.mp (hlip u y δ hδ.le hxy)).2
  have hsum : (∑ a, centeredWidth f q (w a)) ≤
      (∑ a, centeredWidth f q (v a)) + N * (L * δ) := by
    calc
      _ ≤ ∑ a, (centeredWidth f q (v a) + L * δ) := by
        apply sum_le_sum
        intro a _
        linarith only [(abs_le.mp (hlip (v a) (w a) δ hδ.le (hwclose a))).1]
      _ = _ := by rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hright : (∑ a, centeredWidth f q (w a)) / N ≤
      (∑ a, centeredWidth f q (v a)) / N + L * δ := by
    rw [div_le_iff₀ hNp, add_mul, div_mul_cancel₀ _ hNp.ne', mul_comm (L * δ)]
    exact hsum
  have hgrid : centeredWidth f q y ≤ (∑ a, centeredWidth f q (w a)) / N :=
    integer_comparison hf he q y d W hd ρ hρ hy
  change centeredWidth f q u ≤ (∑ a, centeredWidth f q (v a)) / N + ε
  linarith only [hleft, hgrid, hright, herr]

/-- Centered comparison with a one-sided metric hypothesis. Only the specified
upper bounds on pairwise differences are used. -/
theorem comparison (hf : IsSubmodular f) (he : f ∅ = 0) (q u : α → ℝ) (v : ι → α → ℝ)
    (D : α → α → ℝ) {C : ℝ} (hC : 1 ≤ C)
    (hD : ∀ i j, D i j ≤ C * univ.sup' univ_nonempty (fun a => |v a i - v a j|))
    (hu : ∀ i j, |u i - u j| ≤ (128 * C * (Fintype.card ι : ℝ) ^ 3)⁻¹ * D i j) :
    centeredWidth f q u ≤ (∑ a, centeredWidth f q (v a)) / (Fintype.card ι : ℝ) := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hN : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfactor : 0 < 128 * C * (Fintype.card ι : ℝ) ^ 3 :=
    mul_pos (mul_pos (by norm_num) hc) (pow_pos hN _)
  apply comparison_of_gap hf he q u v
  intro i j
  obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' univ_nonempty (fun a => |v a i - v a j|)
  have hh := mul_le_mul_of_nonneg_left (hu i j) hfactor.le
  rw [← mul_assoc, mul_inv_cancel₀ hfactor.ne', one_mul] at hh
  have hd := hD i j
  rw [ha] at hd
  refine ⟨a, (mul_le_mul_iff_right₀ hc).mp ?_⟩
  linarith only [hh, hd]

/-- The full assertion for a base attaining the support at the center. -/
theorem prescribed_center (hf : IsSubmodular f) (he : f ∅ = 0) (q u : α → ℝ)
    {g : α → ℝ} (hg : IsBase f g) (hq : lovasz f q = ∑ i, q i * g i)
    (v : ι → α → ℝ) (D : α → α → ℝ) {C : ℝ} (hC : 1 ≤ C)
    (hD : ∀ i j, D i j ≤ C * univ.sup' univ_nonempty (fun a => |v a i - v a j|))
    (hu : ∀ i j, |u i - u j| ≤ (128 * C * (Fintype.card ι : ℝ) ^ 3)⁻¹ * D i j) :
    lovasz f (q + u) - (∑ i, (q + u) i * g i) ≤ centeredWidth f q u ∧
      centeredWidth f q u ≤ (∑ a, centeredWidth f q (v a)) / (Fintype.card ι : ℝ) :=
  ⟨residual_le_width hg hq u, comparison hf he q u v D hC hD hu⟩

end SFM.Discrete
