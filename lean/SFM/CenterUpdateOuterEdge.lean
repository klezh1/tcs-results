module

public import SFM.CenterUpdateOuterScale

/-!
# Geometric content of a direct boosted edge

The control argument uses the frozen disagreement in the offset,
so all comparisons below explicitly pass through the last reset.
A failure of both short and ordinary bounds forces a small distance
to the exterior for each endpoint and a low birth coefficient.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current
open Finset Budget EpochCounts LiveProgress
open scoped Classical
noncomputable section

variable {V Ω σ κ : Type} [Fintype V] [Fintype Ω] [Fintype κ] {s : Scale}
    (H : Current s V Ω σ κ)

theorem raw_control (i j : V) :
    H.now.raw i j ≤ 2 * H.reset.raw i j :=
  (H.reset.stored_range H.now
    (H.base_mass.trans (s.mono (by decide))) (H.mass.trans (s.mono (by decide)))
    (b_small s) H.stored i j).2

theorem ordinary_control {i j : V} (hl : s.p (-30432000) ≤ H.reset.raw i j) :
    H.now.d i j ≤ 4 * H.reset.raw i j := by
  have hh := H.mass.trans ((s.mono (show (-31360000 : ℤ) ≤ -30432000 by decide)).trans hl)
  linarith only [H.now.d_le_g i j,H.now.g_le_raw i j,H.raw_control i j,hh,H.reset.raw_nn i j]

theorem coeff_bound (i j : V) :
    H.coeff.a (H.reset.rep H.priority i) * H.reset.raw i j ≤ H.G.base i j :=
  (weight_dominates (H.reset.raw_le i j)).trans
    (le_add_of_nonneg_left (discount_nn s (H.reset.raw_nn i j)))

variable {D : ℝ} (k : κ) (i j : V)

structure Hard (D : ℝ) : Prop where
  floor : 1 ≤ s.p 31232001 * D
  dense : 1 ≤ s.p 16128513 * D
  small : D ≤ s.p (-15872001)
  direct : D < s.p (-15872000) * H.reset.raw i j
  low : H.coeff.a (H.reset.rep H.priority i) < s.p (-15872000)
  thin : Boost.M H.G k i j ≤ s.p (-960001)
  shallow : Boost.M H.G k i j < H.reset.raw i j
  close : |H.q i - H.q j| ≤ 16 * D

theorem classify (hd : Boost.plus H.G k H.q (s.p (-14912000)) i j ≤ D) :
    H.now.raw i j ≤ s.p 800001 * D ∨
      ((1 ≤ s.p 31232001 * D ∧ H.now.d i j ≤ s.p 15872001 * D) ∨ H.Hard k i j D) := by
  obtain ⟨he,hb⟩ := max_le_iff.mp hd
  have ht : H.G.base i j ≤ D := (le_add_of_nonneg_right (by positivity)).trans he
  have hh := (H.discount_le_base i j).trans ht
  have hn := H.reset.raw_nn i j
  rcases le_total (H.reset.raw i j) (s.p (-30432000)) with hs | hs
  · exact .inl (Exterior.charge s (by decide) hn ((H.raw_control i j).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hn)) ((discount_short s hn hs).trans hh))
  right
  have hf : 1 ≤ s.p 31232001 * D :=
    Exterior.unit_bound s (by decide) ((discount_long s hs).trans hh)
  rcases le_or_gt (H.now.d i j) (s.p 15872001 * D) with hav|hav
  · exact .inl ⟨hf,hav⟩
  right
  obtain ⟨hd',hd''⟩ := Exterior.empirical s (H.now.d_le i j) hn (H.ordinary_control hs) hav
  refine ⟨hf,Exterior.dense s hn hh hd',hd''.le,hd',?_,?_,?_,?_⟩
  · exact lt_of_not_ge fun hn' => hd'.not_ge
      ((mul_le_mul_of_nonneg_right hn' hn).trans ((H.coeff_bound i j).trans ht))
  · apply le_of_mul_le_mul_left _ (s.positive (-14912000))
    rw [s.mul]
    exact hb.trans hd''.le
  · exact lt_of_not_ge fun hn' => hd'.not_ge
      ((mul_le_mul (s.mono (by decide)) hn' hn (s.nn _)).trans hb)
  · unfold edge at he
    linarith only [he,H.G.base_pseudo.nonneg i j]

end
end SFM.CenterUpdate.Current
