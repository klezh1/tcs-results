module

public import SFM.BaseFieldPairPrice
public import SFM.FilterMeshField
public import SFM.LiveProgressAtoms
import Mathlib.Tactic.Positivity

/-!
# Opposite prices control an entire retained primary region

A pressure witness on one opposite pair bounds the width of the
mathematical cell. Consequently every physical leader in the enlarged
region still has a coefficient comparable to the witness's.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Budget CenterUpdate BaseField BaseField.Windows
open scoped Classical
noncomputable section

def contactFactor (d : ℕ) := 32 / plateau d

theorem contactFactor_pos (d : ℕ) : 0 < contactFactor d :=
  div_pos (by norm_num) (plateau_pos d)

variable {V : Type} [Fintype V] {s : Scale} {d : ℕ}

theorem Room.contactFactor_le (H : Room s V d) : contactFactor d ≤ s.p 1 := by
  have hh : d+1 ≤ Fintype.card (Core V d) := by
    unfold Core PrimarySlot RampSlot
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
      Fintype.card_fin,Sparse.slot_card]
    apply le_trans _ (Nat.le_succ _)
    apply Nat.le_mul_of_pos_right
    have hb := bins_pos (Fintype.card V)
    unfold Sparse.levels
    positivity
  have ha : (d:ℝ)+1 ≤ (Fintype.card (Core V d):ℝ) := by exact_mod_cast hh
  have hc : 1 ≤ (Fintype.card (Core V d):ℝ) :=
    le_trans (le_add_of_nonneg_left (Nat.cast_nonneg d)) ha
  have hu : (Fintype.card (Core V d):ℝ) ≤ (Fintype.card (Core V d):ℝ)^3 := by
    simpa using pow_le_pow_right₀ hc (by decide : 1 ≤ 3)
  rw [contactFactor,plateau,div_div_eq_mul_div,div_one]
  linarith only [ha,hc,hu,H.primary]

theorem width_floor {N : ℕ} (hd : Repair.Dyadic.Good s d) (v : Direction N d) :
    s.p (-32000384) ≤ FilterMesh.width v := by
  have hh : 1 ≤ (2:ℝ) ^ (v.1.val-v.2.2.val) := one_le_pow₀ one_le_two
  refine hd.lower.trans ?_
  change _ ≤ 2 * ((2:ℝ) ^ (v.1.val-v.2.2.val) * Repair.Dyadic.unit d)
  exact (le_mul_of_one_le_left (Repair.Dyadic.unit_pos _).le hh).trans
    (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hh)
      (Repair.Dyadic.unit_pos _).le) one_le_two)

private theorem price_noise {h : ℝ} (R : Room s V d) (hh : s.p (-32000384) ≤ h) :
    4 * s.p 64 / plateau d * s.p (-14000000) ≤ 1 / 4 ∧
    4 * s.p 64 / plateau d * s.p (-14000000) * (14 * s.p (-31360000)) ≤ h / 4 := by
  have hb : 4 * s.p 64 / plateau d ≤ s.p 65 := by
    have hu := mul_le_mul_of_nonneg_right R.contactFactor_le (s.nn 64)
    rw [s.mul,contactFactor,div_mul_eq_mul_div] at hu
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 32) (s.nn 64))
      (plateau_pos d).le).trans hu
  have hp := mul_le_mul_of_nonneg_right hb (s.nn (-14000000))
  rw [s.mul] at hp
  have hz := mul_le_mul_of_nonneg_right hp (s.nn (-31360000))
  rw [s.mul] at hz
  constructor
  · linarith only [hp,s.nn (65 + -14000000),
      s.small (show (65:ℤ) + -14000000 < 0 by decide)]
  · rw [mul_left_comm _ (14:ℝ)]
    apply le_trans (mul_le_mul_of_nonneg_left hz (by norm_num : 0 ≤ (14:ℝ)))
    have margin {u v : ℤ} (ha : u+2 ≤ v) : 14 * s.p u ≤ s.p v / 4 := by
      linarith only [s.nn u,s.step_le (show u < u+1 by omega),
        s.step_le (show u+1 < v by omega)]
    exact (margin (u := 65 + -14000000 + -31360000) (v := -32000384) (by decide)).trans
      (div_le_div_of_nonneg_right hh (by norm_num))

variable {Ω σ κ : Type} [Fintype Ω] [Fintype κ] {H : Current s V Ω σ κ}

theorem field_contact (hs : Strong H) (R : Room s V d) {h : ℝ}
    (hh : s.p (-32000384) ≤ h) {i j : V} (hq : |H.q i - H.q j| ≤ h/2)
    (hp : h ≤ 4 * s.p 64 / plateau d * H.G.base i j) {t : ℝ}
    (ht : H.now.raw i j ≤ 2 * t) (ht' : 0 ≤ t) :
    h ≤ contactFactor d * s.p 64 * price s (coeff H i) t := by
  have hh' := (s.nn _).trans hh
  have hu := (bound_above H hs i j).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add (hq.trans (half_le_self hh')) le_rfl) (s.nn _)))
  have hP : 0 ≤ 4 * s.p 64 / plateau d :=
    div_nonneg (mul_nonneg (by norm_num) (s.nn 64)) (plateau_pos d).le
  have hn := price_noise R hh
  have hm := absorb_contact s hP hh' hp hu hn.1 hn.2
  have hd := (price_mono s (a := coeff H i) (H.coeff.nn _) ht).trans (price_double s ht')
  refine hm.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_)
  unfold contactFactor
  ring

theorem width_bound {h a t : ℝ} (R : Room s V d)
    (ha : a ≤ s.p (-15872000)) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : h ≤ contactFactor d * s.p 64 * price s a t) :
    h ≤ 2 * s.p (-15871935) := by
  have hm := mul_le_mul_of_nonneg_right R.contactFactor_le (s.nn 64)
  rw [s.mul] at hm
  refine hc.trans ((mul_le_mul_of_nonneg_left (price_unit s ha ht ht')
    (mul_nonneg (contactFactor_pos d).le (s.nn _))).trans
    ((mul_le_mul_of_nonneg_right hm (mul_nonneg zero_le_two (s.nn _))).trans_eq ?_))
  rw [mul_left_comm,s.mul]
  rfl

theorem near_leader (hs : Strong H) {h : ℝ} (hh : h ≤ 2 * s.p (-15871935))
    {l : ℤ} {i j : V} (hi : inside h l (H.q i)) (hj : inside h l (H.q j)) :
    coeff H i ≤ 2 * coeff H j := by
  have hd : |H.q i - H.q j| ≤ 2*h := by
    unfold inside lo BaseField.Windows.hi at hi hj
    refine abs_sub_le_iff.mpr ?_
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]
  have hu : |H.q i - H.q j| + 14 * s.p (-31360000) ≤ 18 * s.p (-15871935) := by
    linarith only [hd, hh, s.mono (show (-31360000:ℤ) ≤ -15871935 by decide)]
  have he := (coeff_near H hs i j).trans (mul_le_mul_of_nonneg_left hu (s.nn _))
  rw [mul_left_comm, s.mul] at he
  have hl : s.p (-16000256) ≤ coeff H j := H.coeff.lo _
  linarith only [he,hl,le_abs_self (coeff H i - coeff H j),
    s.nn (-14000000 + -15871935),
    s.step_le (show (-14000000:ℤ) + -15871935 < -16000256 by decide)]

end
end SFM.LiveProgress.Reset

