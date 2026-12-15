module

public import SFM.LiveProgressMeasured

/-!
# Scalar ranges for the ratio grid

The measured exchange charge of a single sparse family never exceeds
the common normalizer. Dividing by twice the period yields a ratio
in the public range of the terminal mesh.
-/

@[expose] public section
namespace SFM.LiveProgress.Frame
open Finset Slab
noncomputable section

variable {α ι σ β Ω Z : Type*} {U : Type} {H : U → Type} {W : ∀ i, H i → Type}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι} {A : Frame D r t Ω}
  {s : Budget.Scale}

theorem exchange_le (A : Frame D r t Ω) (o : Ω) (ho : o ∈ A.ν.support) :
    A.B o ≤ A.θ o := by
  rw [A.θ_eq]
  linarith only [A.slab_nn o,A.endpoint_nn o,mul_nonneg t.κ_pos.le (A.M_nn o ho)]

theorem period_lower {ζ : ℝ} (hz : s.p (-32000384) ≤ ζ) (n k : ℕ) :
    s.p (-32000384) ≤ Sparse.period ζ n k := by
  have hp := (s.nn _).trans hz
  exact hz.trans (le_mul_of_one_le_left hp
    (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n-k)) |>.trans
      (le_mul_of_one_le_left (by positivity) one_le_two))

theorem grid_rate {x : ℝ} (hx : s.p (-32000384) ≤ x) :
    1 ≤ 2 * x * s.n ^ 10 := by
  have hn := zero_le_one.trans s.one_le
  have hi := mul_le_mul_of_nonneg_right hx (pow_nonneg hn 10)
  rw [← InternalPrice.Rates.power, s.mul] at hi
  rw [← InternalPrice.Rates.power]
  have hv := (s.pzero.ge.trans (s.mono
    (show (0 : ℤ) ≤ -32000384 + 32000000 * (10 : ℕ) by decide))).trans hi
  linarith only [hv]

theorem Windows.weight_range {W : Type*} [Fintype W] (B : A.Windows W) {x : ℝ}
    (hx : s.p (-32000384) ≤ x) {o : Ω} (ho : o ∈ A.ν.support)
    (hl : 0 ≤ B.charge x o) (hu : B.charge x o ≤ A.θ o) :
    0 ≤ B.weighted o ∧ B.weighted o ≤ s.n ^ 10 * A.θ o := by
  have hp := mul_pos zero_lt_two ((s.positive _).trans_le hx)
  rw [charge_eq] at hl hu
  refine ⟨nonneg_of_mul_nonneg_right hl hp, (mul_le_mul_iff_right₀ hp).mp (hu.trans ?_)⟩
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (A.θ_nn o ho) (grid_rate hx)

variable [Fintype Z] [Fintype U] [∀ i, Fintype (H i)] [∀ i j, Fintype (W i j)]
  {z : Z → ι → ℝ} {v : U → ι → ℝ}
  {B : ∀ i j, A.Windows (W i j)} {height : ∀ i, H i → ℝ}
  {b : ∀ i j, W i j → Ω → ℝ}

theorem Profile.range (P : A.Profile z v B height b) (i : U) (j : H i)
    (hx : s.p (-32000384) ≤ height i j) (o : Ω) (ho : o ∈ A.ν.support) :
    0 ≤ (B i j).weighted o ∧ (B i j).weighted o ≤ s.n ^ 10 * A.θ o := by
  refine (B i j).weight_range hx ho (P.charge_nn ho i j) ?_
  apply le_trans _ (A.exchange_le o ho)
  rw [P.measurable o ho]
  apply le_trans _ (le_add_of_nonneg_left (A.integral_nn z o))
  apply le_trans _ (single_le_sum (fun u _ => sum_nonneg fun t _ => P.charge_nn ho u t)
    (mem_univ i))
  exact single_le_sum (fun t _ => P.charge_nn ho i t) (mem_univ j)

end
end SFM.LiveProgress.Frame
