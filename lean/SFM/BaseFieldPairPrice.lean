module

public import SFM.BaseFieldContact
public import SFM.CenterUpdateHost
public import SFM.LiveProgressReset

/-!
# Physical prices after conditioning

The actual interpolated coefficient at birth has a much smaller
Lipschitz constant than the generic one needed by the center. This
absorbs the drift between birth and the current rounded position,
including changes of representatives at reset.
-/

@[expose] public section
namespace SFM.CenterUpdate.Density
open Budget
noncomputable section

variable (s : Scale)

private theorem primary_slope :
    s.p (-15872000) * (slope s * (10 / s.p (-960000))) ≤ s.p (-14000000) := by
  have hb := s.positive (-960000)
  rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ hb, s.mul]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_self (s.nn 128256)) (s.nn (-15872000))
  rw [s.mul] at h
  unfold slope
  linarith only [h, s.nn (-15872000 + 128256),
    s.step_le (show (-15872000 : ℤ) + 128256 < -14000000 + -960000 by decide)]

theorem primary_lip (D : Set ℝ) (x y : ℝ) :
    |coeff s D x - coeff s D y| ≤ s.p (-14000000) * |x-y| := by
  have hp (t : ℝ) : 0 < coeff s D t := (s.positive _).trans_le (coeff_range s D t).1
  have hh (a b : ℝ) : coeff s D a - coeff s D b ≤ s.p (-14000000) * |a-b| := by
    refine (exp_gap (hp a) (hp b)).trans ((mul_le_mul (coeff_range s D a).2
      (log_lip s D a b) (abs_nonneg _) (s.nn _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (primary_slope s) (abs_nonneg _)
  refine abs_sub_le_iff.mpr ⟨hh x y, ?_⟩
  rw [abs_sub_comm]
  exact hh y x

end
end SFM.CenterUpdate.Density

namespace SFM.LiveProgress.Reset
open Budget CenterUpdate BaseField EpochCounts
open scoped Classical
noncomputable section

variable {V Ω σ κ : Type*} [Fintype V] [Fintype Ω] [Fintype κ]
    {s : Scale} (H : Current s V Ω σ κ)

def Strong := ∀ i j, |H.coeff.a i - H.coeff.a j| ≤
  s.p (-14000000) * |H.birth.p i - H.birth.p j|

theorem strong_at {L : Type*} [Fintype L] {n : ℕ} {E : Host.Epoch s n V L Ω}
    {R T : E.Row} {Z : Finset V} (W : E.Watch R T Z) : Strong W.current :=
  fun i j => Density.primary_lip s (Density.dense s E.first E.B.free) (E.first.p i) (E.first.p j)

theorem rep_near (i : V) :
    |H.q i - H.birth.p (H.reset.rep H.priority i)| ≤ 7 * s.p (-31360000) := by
  have hr := H.birth.birth_raw H.reset H.base_fresh (xi_small s) H.base_mass i
    (H.reset.rep H.priority i)
  rw [H.reset.rep_zero] at hr
  linarith only [H.q_birth i, H.birth.p_gap i (H.reset.rep H.priority i), hr,
    abs_sub_le (H.q i) (H.birth.p i) (H.birth.p (H.reset.rep H.priority i))]

theorem coeff_near (h : Strong H) (i j : V) :
    |coeff H i - coeff H j| ≤
      s.p (-14000000) * (|H.q i - H.q j| + 14 * s.p (-31360000)) := by
  refine (h (H.reset.rep H.priority i) (H.reset.rep H.priority j)).trans
    (mul_le_mul_of_nonneg_left ?_ (s.nn _))
  have hi := rep_near H i
  rw [abs_sub_comm] at hi
  linarith only [hi, rep_near H j,
    abs_sub_le (H.birth.p (H.reset.rep H.priority i)) (H.q i) (H.birth.p (H.reset.rep H.priority j)),
    abs_sub_le (H.q i) (H.q j) (H.birth.p (H.reset.rep H.priority j))]

theorem bound_above (h : Strong H) (i j : V) :
    H.G.base i j ≤ 2 * price s (coeff H i) (H.now.raw i j) +
      s.p (-14000000) * (|H.q i - H.q j| + 14 * s.p (-31360000)) := by
  have hu := (H.reset.stored_range H.now (H.base_mass.trans (reject_small s))
    (H.mass.trans (reject_small s)) (b_small s) H.stored i j).1
  have hm := (price_mono s (a := coeff H i) (H.coeff.nn _)
    (show H.reset.raw i j ≤ 2 * H.now.raw i j by linarith only [hu])).trans
    (price_double s (H.now.raw_nn i j))
  change CenterUpdate.offset s (coeff H) H.reset.raw i j ≤ _
  unfold CenterUpdate.offset
  linarith only [hm, coeff_near H h i j,
    weight_upper (a := coeff H i) (b := coeff H j) (H.reset.raw_nn i j),
    (show price s (coeff H i) (H.reset.raw i j) =
      coeff H i * H.reset.raw i j + discount s (H.reset.raw i j) from rfl)]

theorem bound_below (i j : V) :
    price s (coeff H i) (H.now.raw i j) ≤ 2 * H.G.base i j := by
  have hu := (H.reset.stored_range H.now (H.base_mass.trans (reject_small s))
    (H.mass.trans (reject_small s)) (b_small s) H.stored i j).2
  refine (price_mono s (H.coeff.nn _) hu).trans
    ((price_double s (H.reset.raw_nn i j)).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two))
  change price s (coeff H i) (H.reset.raw i j) ≤ CenterUpdate.offset s (coeff H) H.reset.raw i j
  rw [price, CenterUpdate.offset,add_comm]
  exact add_le_add le_rfl (weight_dominates (H.reset.raw_le _ _))

end
end SFM.LiveProgress.Reset

