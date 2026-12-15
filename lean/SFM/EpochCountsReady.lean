module
public import SFM.EpochCountsLadder
public import SFM.CenterUpdateLive

/-!
# A live support list supplies the ordinary drift hypotheses

The two fixed labels are exempt from the matching rule. Their pair
bounds follow directly from the relative change checks. The sum of
all extension and bundle factors fits strictly inside the allowance
for center transport.
-/

@[expose] public section
namespace SFM.EpochCounts

open Finset Budget CenterUpdate Ticks Ticks.History
open scoped Classical
noncomputable section

variable {s : Scale} {n : ℕ} {α Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
  {D : Grid s n} {u : Visit α Ω} {v : Visit α Ω'} {lo hi : α}

theorem label_height [Fintype α] (hn : 2 ≤ n) (hc : Fintype.card α ≤ n+2) :
    height α ≤ matchingFactor n := by
  have hh : Fintype.card α ≤ 2^(Nat.log 2 (n^3)+1) := by
    refine hc.trans (le_trans ?_ (Nat.lt_pow_succ_log_self Nat.one_lt_two (n^3)).le)
    have hp := Nat.pow_le_pow_right (n := n) (by omega) (by decide : 2 ≤ 3)
    nlinarith
  have hp := Nat.clog_le_of_le_pow hh
  unfold height
  exact le_trans (by omega) (levels_small n)

theorem clock_huge (n : ℕ) : (1024 : ℝ) ≤ matchingFactor n := by
  have h := clockExponent_pos (n+2)
  rw [matchingFactor, clockFactor, ← pow_mul]
  exact_mod_cast (show (1024 : ℕ) ≤ 2^10 by decide).trans
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (by omega : 10 ≤ 38 * clockExponent (n+2) * 3))

theorem slots_le [Fintype α] (hn : 2 ≤ n) (hc : Fintype.card α ≤ n+2)
    (hm : (matchingFactor n : ℝ)^4 ≤ s.p 1) :
    (Fintype.card (Slot D α) : ℝ) ≤ s.p 2 := by
  have h₁ : (Fintype.card D.Radius : ℝ) ≤ matchingFactor n :=
    Nat.cast_le.mpr (D.card.trans (levels_small n))
  have h₂ : (Fintype.card (ScaleIndex n) : ℝ) ≤ matchingFactor n := by
    rw [Nat.cast_le,Fintype.card_fin]
    exact le_trans (by omega) (levels_small n)
  have h₃ : (Fintype.card (Pass α) : ℝ) ≤ matchingFactor n := by
    rw [Nat.cast_le,Fintype.card_fin]
    exact label_height hn hc
  have h₄ : (matchingFactor n : ℝ) ≤ s.p 1 :=
    (le_self_pow₀ (by linarith only [clock_huge n]) (by decide : (4:ℕ) ≠ 0)).trans hm
  unfold Slot Part
  simp only [Fintype.card_prod, Fintype.card_option, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
  refine (mul_le_mul h₁ (add_le_add_left
    (mul_le_mul h₂ (mul_le_mul h₃ h₃ (by positivity) (by positivity))
      (by positivity) (by positivity)) _) (by positivity) (by positivity)).trans ?_
  linarith only [h₄, hm, s.nn 1, s.step_le (show (1:ℤ) < 2 by decide)]

theorem exempt (A : Coefficients s u) (hu : u.Ends lo hi) (hv : v.Ends lo hi)
    (h : u.Fresh v (s.p (-4))) {r : ℝ} (hr : 0 ≤ r)
    {i j : α} (hj : j = lo ∨ j = hi) :
    |(v.p i - u.p i) - (v.p j - u.p j)| ≤ 16 * s.p (-4) * A.direct r i j := by
  have hx : |(v.p i - u.p i) - (v.p j - u.p j)| ≤ s.p (-4) * |u.p i - u.p j| := by
    rcases hj with rfl | rfl
    · simpa only [hv.ordinary.1, hu.ordinary.1, sub_self, sub_zero, (hv.ordinary_edges i).1,
        (hu.ordinary_edges i).1,abs_of_nonneg (u.p_range i).1] using h i j
    · rw [hv.ordinary.2, hu.ordinary.2, sub_self, sub_zero, abs_sub_comm (u.p i),
        abs_of_nonneg (sub_nonneg.mpr (u.p_range i).2)]
      simpa only [(hv.ordinary_edges i).2, (hu.ordinary_edges i).2,
        sub_sub_sub_cancel_left, abs_sub_comm (u.p i) (v.p i)] using h i j
  have hd : |u.p i - u.p j| / 16 ≤ A.direct r i j :=
    (le_add_of_nonneg_left ((offset_pseudo s A.nn u.d_pseudo u.d_le).nonneg i j)).trans
      (le_add_of_nonneg_right (mul_nonneg hr (u.d_pseudo.nonneg _ _)))
  linarith only [hx,mul_le_mul_of_nonneg_left hd (s.nn (-4))]

namespace Stack
variable [Fintype α] (S : Stack D α) (t : ℕ) (A : Coefficients s u)

/-- The greedy matching rule needs only the two unfixed endpoints. -/
def Clear (v : Visit α Ω') (lo hi : α) :=
  ∀ k, ∀ i ∉ S.support k t, ∀ j ∉ S.support k t, i ≠ lo → i ≠ hi → j ≠ lo → j ≠ hi →
    |(v.p i - u.p i) - (v.p j - u.p j)| ≤ s.p (-4) * A.direct (D.radius k) i j

theorem quiet (h : S.Live t) (hu : u.Ends lo hi) (hv : v.Ends lo hi)
    (hf : u.Fresh v (s.p (-4))) (hq : S.Clear t A v lo hi) :
    (S.ladder t h).Quiet A (fun i => v.p i - u.p i) (16 * s.p (-4)) := by
  intro k hk i hi' j hj'
  have hk' := (D.positive k).le
  by_cases hj : j = lo ∨ j = hi
  · exact exempt A hu hv hf hk' hj
  by_cases hi : i = lo ∨ i = hi
  · have he := exempt (i := j) A hu hv hf hk' hi
    rw [abs_sub_comm, (A.direct_pseudo hk').symm] at he
    exact he
  push Not at hi hj
  have hh := hq (D.index k) i (mem_compl.mp hi') j (mem_compl.mp hj') hi.1 hi.2 hj.1 hj.2
  rw [D.at_index hk] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (s.nn _) (by norm_num))
    ((A.direct_pseudo hk').nonneg _ _))

theorem slack (hn : 2 ≤ n) (hc : Fintype.card α ≤ n+2)
    (hm : (matchingFactor n : ℝ)^4 ≤ s.p 1) (h : S.Live t) :
    4 * (S.ladder t h).loss (16 * s.p (-4)) (32 * height α) ≤ s.p (-3) / 16 ∧
    32 * s.p (-4) ≤ s.p (-3) / 16 ∧ s.p (-3) / 16 ≤ 1/16 := by
  apply (S.ladder t h).slack (by positivity)
  have h₁ : (D.last : ℝ) ≤ matchingFactor n :=
    Nat.cast_le.mpr ((Nat.le_succ _).trans (D.length.trans (levels_small n)))
  have h₂ : (height α : ℝ) ≤ matchingFactor n := Nat.cast_le.mpr (label_height hn hc)
  have h₃ : 1 ≤ (matchingFactor n : ℝ) := by linarith only [clock_huge n]
  have h₄ := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h₅ := pow_le_pow_left₀ (show (0:ℝ) ≤ 1024 by norm_num) (clock_huge n) 2
  have h₆ := mul_le_mul_of_nonneg_right h₅ (sq_nonneg (matchingFactor n : ℝ))
  change 16 * (4 * (2 + (D.last : ℝ) * (3 * (4 + 2 * (32 * height α)))) * 16) ≤ _
  linarith only [hm,h₁,h₃,h₄,h₆,le_self_pow₀ h₃ (by decide : (2:ℕ) ≠ 0)]

def for_center (P : Decks D u) (hn : 2 ≤ n) (ha : s.n = (n:ℝ))
    (hc : Fintype.card α ≤ n+2) (hm : (matchingFactor n : ℝ)^4 ≤ s.p 1)
    (hd : ∀ i j, i ≠ j → s.p (-32000032) ≤ u.d i j) (h : S.Live t)
    (hu : u.Ends lo hi) (hv : v.Ends lo hi) (hf : u.Fresh v (s.p (-4)))
    (hq : S.Clear t A v lo hi) (hr : 1 - v.z ≤ s.p (-31360000)) :
    CenterUpdate.Ready A v (S.stored P t) (s.p (-3) / 16) :=
  ⟨S.ladder t h, _, by positivity, D.upper, S.quiet t A h hu hv hf hq,
    S.covered P t A hn ha hd h, (S.slack t hn hc hm h).1, hf, hr⟩

theorem same_high (P : Decks D u) {t' : ℕ}
    (hh : ∀ k, s.p (-960000) < D.radius k → S.support k t = S.support k t')
    (w : Slot D α) (hw : s.p (-960000) < (S.stored P t).r w) :
    (S.stored P t).exterior w = (S.stored P t').exterior w := by
  rcases w with ⟨k, _ | ⟨g,f,j⟩⟩
  · change s.p (-960000) < D.radius k at hw
    change (S.piece P t k none)ᶜ = (S.piece P t' k none)ᶜ
    rw [piece,piece,hh k hw]
  · change s.p (-960000) < D.radius k at hw
    change (S.piece P t k (some (g,f,j)))ᶜ = (S.piece P t' k (some (g,f,j)))ᶜ
    rw [piece,piece,ite_eq_right hw.not_ge,ite_eq_right hw.not_ge]

end Stack
end
end SFM.EpochCounts
