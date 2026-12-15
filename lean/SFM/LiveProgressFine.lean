module

public import SFM.LiveProgressDesign
public import SFM.InformationCostLargeInteger

/-!
# End the absolute mesh at the physical clock

The last transport scale already separates every pair and both
endpoints. No extra refinement levels are required.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open CenterUpdate PriceTransport Repair
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
include R

theorem depth_bound (h : InformationCost.Large s n) :
    d ≤ Nat.clog 2 (n^2) := by
  have hs := Nat.clog_mono_right 2 (h.dyadic R.tick)
  rw [Nat.clog_pow _ _ (by decide)] at hs
  exact hs

theorem exact_fine :
    Mesh.Fine (boosted P k (s.p (-14912000))) (Boost.radii P.angular)
      (2 * Boost.distortion (Fintype.card V)) d := by
  have h := boost_floor P k (s.p (-14912000))
  have e : Mesh.scale d ≤ 8 * s.p (-32000384) := by
    rw [Mesh.scale,show (4 : ℝ) = 4 * 1 from (mul_one _).symm,mul_div_assoc]
    change 4 * Dyadic.unit d ≤ _
    linarith only [R.tick.upper]
  refine ⟨fun i => le_trans ?_ (h.radius i),fun i j hij => lt_of_lt_of_le ?_ (h.distinct i j hij)⟩
  · linarith only [e,s.step_le (show (-32000384 : ℤ) < -32000320 by decide),
      s.nn (-32000384)]
  · have hc := mul_le_mul_of_nonneg_left (Boost.distortion_le R.room.auxiliary)
      (show (0:ℝ) ≤ 2 by norm_num)
    have he := mul_le_mul hc e (Mesh.scale_pos _).le (mul_nonneg zero_le_two (s.nn _))
    rw [mul_mul_mul_comm,s.mul] at he
    linarith only [he,s.step_le (show (1:ℤ) + -32000384 < -32000320 by decide),
      s.positive (1 + -32000384)]

end
end SFM.LiveProgress.Reset.Design
