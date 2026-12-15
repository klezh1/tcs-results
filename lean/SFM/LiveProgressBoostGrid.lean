module

public import SFM.LiveProgressBoost

/-!
# Rounded auxiliary coordinates on a single support

Subtracting the common exterior value before rounding makes all new
coordinates vanish off the selected support. The rounding error is
additive for one pair. A lower bound on positive base distances then
pays for it uniformly, both in separation and in the width comparison.
-/

@[expose] public section
namespace SFM.LiveProgress.Boost
open Finset CenterUpdate
noncomputable section

def rounded (δ x : ℝ) := δ * (⌊x / δ⌋ : ℝ)

theorem rounded_range {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    x - δ ≤ rounded δ x ∧ rounded δ x ≤ x := by
  have h₁ := (le_div_iff₀ hδ).mp (Int.floor_le (x / δ))
  have h₂ := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x / δ))
  unfold rounded
  constructor <;> linarith only [h₁, h₂]

theorem rounded_distance {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |(|rounded δ x - rounded δ y|) - (|x - y|)| ≤ δ :=
  (abs_abs_sub_abs_le _ _).trans (abs_le.mpr (by
    obtain ⟨a,b⟩ := rounded_range hδ x
    obtain ⟨c,d⟩ := rounded_range hδ y
    constructor <;> linarith only [a,b,c,d]))

variable {χ J : Type*} [Fintype χ] [DecidableEq χ]
  (G : Geometry χ J) (key : J) (γ δ : ℝ)

def distortion (n : ℕ) := 16 * (Sparse.levels n : ℝ)

theorem distortion_ge (n : ℕ) : 4 ≤ distortion n := by
  have h : (1 : ℝ) ≤ Sparse.levels n := Nat.one_le_cast.mpr (Sparse.levels_pos n)
  unfold distortion
  linarith only [h]

structure Net (w : Sparse.Slot (Fintype.card χ) → χ → ℝ) : Prop where
  mesh : ∀ k i, ∃ m : ℤ, w k i = δ * m
  vanishes : ∀ k i, i ∈ G.outside key → w k i = 0
  upper : ∀ k i j, |w k i - w k j| ≤ γ * M G key i j + δ
  lower : ∀ i j, ∃ k, γ * M G key i j ≤
    distortion (Fintype.card χ) * (|w k i - w k j| + δ)

theorem exists_net (hγ : 0 ≤ γ) (hδ : 0 < δ) :
    ∃ w, Net G key γ δ w := by
  obtain ⟨a, ha⟩ := G.available key
  have hm := M_pseudo G key
  have hroot : Anchor.Geometry univ (M G key) :=
    ⟨⟨a, mem_univ _⟩, fun i _ => hm.self i, fun i _ j _ => hm.symm i j,
      fun i _ j _ k _ => hm.triangle i j k⟩
  obtain ⟨z, hl, hs⟩ := Sparse.separate hroot
  let v := fun k i => γ * (z k i - z k a)
  have hv (k i j) : |v k i - v k j| = γ * |z k i - z k j| := by
    unfold v
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg hγ]
  refine ⟨fun k i => rounded δ (v k i), fun k i => ⟨_, rfl⟩, ?_, ?_, ?_⟩
  · intro k i hi
    have he := hl k i a
    rw [M, Sparse.contract_zero (G.available key) G.raw_pseudo hi ha, abs_nonpos_iff,
      sub_eq_zero] at he
    simp [v, he, rounded]
  · intro k i j
    have he := (abs_le.mp (rounded_distance hδ (v k i) (v k j))).2
    rw [hv] at he
    linarith only [he, mul_le_mul_of_nonneg_left (hl k i j) hγ]
  · intro i j
    obtain ⟨k, hk⟩ := hs i j
    have hpos : 0 < distortion (Fintype.card χ) :=
      lt_of_lt_of_le (by norm_num) (distortion_ge _)
    have ht := (div_le_iff₀ hpos).mp hk
    have he := (abs_le.mp (rounded_distance hδ (v k i) (v k j))).1
    rw [hv] at he
    refine ⟨k, ?_⟩
    apply le_trans (mul_le_mul_of_nonneg_left ht hγ)
    rw [mul_comm _ (distortion _), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [he]) hpos.le

variable {G key γ δ} {w : Sparse.Slot (Fintype.card χ) → χ → ℝ}
  {p : χ → ℝ} {s : Budget.Scale}

theorem mesh_error {d : ℝ} (hd : s.p (-32000321) ≤ d) (hδ : δ ≤ s.p (-96000000)) :
    δ ≤ s.p (-63000000) * d := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (s.nn _))
  rw [s.mul]
  exact hδ.trans (s.mono (by decide))

namespace Net
variable (P : Net G key γ δ w)
include P

omit [DecidableEq χ] in
theorem plus_lip {i j : χ} (hf : s.p (-32000321) ≤ edge G.base p i j)
    (hδ : δ ≤ s.p (-96000000)) (k : Sparse.Slot (Fintype.card χ)) :
    |w k i - w k j| ≤ 2 * plus G key p γ i j := by
  have hd := (mesh_error hf hδ).trans (mul_le_of_le_one_left
    ((s.nn _).trans hf) ((s.mono (by decide)).trans_eq s.pzero))
  rw [two_mul]
  exact (P.upper k i j).trans (add_le_add (le_max_right _ _) (hd.trans (le_max_left _ _)))

omit [DecidableEq χ] in
theorem small_lip [Fintype J] (hb : s.p (-960000) ≤ G.factor key)
    (hγ : γ ≤ s.p (-14911999)) (hδ : δ ≤ s.p (-96000000))
    (k : Sparse.Slot (Fintype.card χ)) {i j : χ}
    (hf : i ≠ j → s.p (-32000321) ≤ edge G.base p i j) :
    |w k i - w k j| ≤ s.p (-13760000) * G.metric p i j := by
  by_cases hij : i = j
  · subst j
    rw [sub_self, abs_zero, (G.pseudo p).self, mul_zero]
  have ht := mesh_error ((hf hij).trans (G.base_le p i j)) hδ
  apply le_trans ((P.upper k i j).trans (add_le_add (small G key p s hb hγ i j) ht))
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ ((G.pseudo p).nonneg i j)
  linarith only [s.mono (show (-63000000 : ℤ) ≤ -13951999 by decide),
    s.step_le (show (-13951999 : ℤ) < -13760000 by decide), s.nn (-13951999)]

end Net
end
end SFM.LiveProgress.Boost
