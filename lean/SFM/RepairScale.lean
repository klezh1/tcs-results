module

public import SFM.RepairMotion
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Physical units for one geometric reset

A single comparison on the real line gives a movement interval in
lattice units. The factor 128 allows a fixed number of extra binary
subdivisions of the original lattice. The integer rounding of the
inverse-third-power threshold is in the favorable direction on each
side. Constants and fixed powers of logarithms fit the one reserved
step of the exponent budget.
-/

@[expose] public section
namespace SFM.Repair

open Finset Budget Filter Real
open scoped Classical
noncomputable section

variable {s : Scale} {P : ℕ} {δ : ℝ}

theorem polylog_reserve (C : ℝ) (hC : 0 < C) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      64 * (C * (log n)^d)^4 ≤ (n : ℝ)^((1 : ℝ)/32000000) := by
  let k := 64 * C^4
  have hk : 0 < k := by unfold k; positivity
  have h := (isLittleO_log_rpow_rpow_atTop ((d * 4 : ℕ) : ℝ)
    (show (0:ℝ) < 1 / 32000000 by norm_num)).bound (inv_pos.mpr hk)
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually h]
    with n hn hl
  refine ⟨hn, ?_⟩
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hl
  rw [mul_pow, ← pow_mul, ← mul_assoc]
  exact (le_inv_mul_iff₀ hk).mp hl

def jumpCap (s : Scale) : ℕ := ⌈8192 * s.p 640384⌉₊

theorem jump_interval (hδ : s.p (-32000384) ≤ 128 * δ) :
    2 * (32 * s.p (-31360000)) ≤ (jumpCap s : ℝ) * δ := by
  have hδ' : 0 ≤ δ := by linarith only [hδ, s.nn (-32000384)]
  have h₁ := mul_le_mul_of_nonneg_left hδ (s.nn 640384)
  rw [s.mul, show (640384 : ℤ) + (-32000384) = -31360000 by decide] at h₁
  have h₂ := mul_le_mul_of_nonneg_right
    (Nat.le_ceil (8192 * s.p 640384)) hδ'
  unfold jumpCap
  linarith only [h₁, h₂]

theorem jump_price (s : Scale) (hp : 8194 ≤ P) :
    (jumpCap s : ℝ) + 1 ≤ P * s.p 640384 := by
  have hp' : (8194 : ℝ) ≤ P := by exact_mod_cast hp
  have he := step_of_small s 640384 (by decide)
  have h₁ := mul_le_mul_of_nonneg_right hp' (s.nn 640384)
  unfold jumpCap
  linarith only [he, h₁, Nat.ceil_lt_add_one (show 0 ≤ 8192 * s.p 640384 from
    mul_nonneg (by norm_num) (s.nn _))]

theorem lattice_cost {x : ℕ} {b c : ℤ} {C : ℝ}
    (hδ : s.p (-32000384) ≤ 128 * δ)
    (hx : (x : ℝ) * δ ≤ C * s.p b) (hc : 128 * C ≤ P)
    (hb : b + 32000384 ≤ c) : (x : ℝ) ≤ P * s.p c := by
  have h₁ := mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right hc (s.nn b)
  have h₃ : (x:ℝ) * s.p (-32000384) ≤ P * s.p b := by
    linarith only [h₁, hx, h₂]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (s.nn 32000384)
  rw [mul_assoc, mul_assoc, s.mul, s.mul, show (-32000384 : ℤ) + 32000384 = 0 by decide,
    s.pzero, mul_one] at h₄
  exact h₄.trans (mul_le_mul_of_nonneg_left (s.mono hb) (Nat.cast_nonneg _))

theorem third (s : Scale) :
    s.p (-10666667) ≤ s.n ^ ((-1:ℝ)/3) ∧ s.n ^ ((-1:ℝ)/3) ≤ s.p (-10666666) := by
  constructor <;> apply Real.rpow_le_rpow_of_exponent_le s.one_le <;> norm_num

theorem large_size {K : ℕ} {r : ℝ}
    (hr : s.n ^ ((-1:ℝ)/3) ≤ r) (hc : (K : ℝ) * r^2 ≤ 1) :
    (K : ℝ) ≤ s.p 21333334 := by
  have h₁ := pow_le_pow_left₀ (s.nn _) ((third s).1.trans hr) 2
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg K)).trans hc
  rw [sq, s.mul, show (-10666667 : ℤ) + (-10666667) = -21333334 by decide] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ (s.nn 21333334)
  rw [mul_assoc, s.mul, show (-21333334 : ℤ) + 21333334 = 0 by decide,
    s.pzero, mul_one, one_mul] at h₃
  exact h₃

theorem large_family {ι : Type*} (I : Finset ι) (r : ι → ℝ) (K : ι → ℕ)
    (hi : I.card ≤ P) (hr : ∀ i ∈ I, s.n ^ ((-1:ℝ)/3) ≤ r i)
    (hc : ∀ i ∈ I, (K i : ℝ) * (r i)^2 ≤ 1) :
    ((∑ i ∈ I, K i : ℕ) : ℝ) ≤ P * s.p 21333334 := by
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun i h => large_size (hr i h) (hc i h))).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (s.nn _)

theorem physical_fits {u : Reset} (hp : 8194 ≤ P)
    (hδ : s.p (-32000384) ≤ 128 * δ)
    (hm : (u.moved : ℝ) ≤ s.p 2944000) (hz : (u.marks : ℝ) ≤ s.p 2240000)
    (hj : u.jump = jumpCap s)
    {C : ℝ} (hc : 128 * C ≤ P)
    (hb : (u.primary : ℝ) * δ ≤ C * s.p (-15871936))
    (hr : (u.sparse : ℝ) * δ ≤ s.n ^ ((-1:ℝ)/3))
    (hl : (u.large : ℝ) ≤ P * s.p 21333334)
    (hf : (u.factor : ℝ) ≤ P * s.p 64) : Fits s P u := by
  refine ⟨hm, hz, hj.symm ▸ jump_price s hp, lattice_cost hδ hb hc (by decide), ?_, hl, hf⟩
  apply lattice_cost (b := -10666666) (C := 1) hδ _ _ (by decide)
  · rw [one_mul]
    exact hr.trans (third s).2
  · rw [mul_one]
    exact_mod_cast (show 128 ≤ P by omega)

end
end SFM.Repair
