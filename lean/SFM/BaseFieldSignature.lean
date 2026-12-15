module

public import SFM.BaseFieldMasks
import Mathlib.Tactic.Positivity

/-!
# Geometry of the signed slot signature

The common shift keeps all slot indices in one coordinate system.
Taking both signs cancels the field terms in the total count and the
position terms when recovering a field. Only the latter estimate uses
the separating property of the fields.
-/

@[expose] public section
namespace SFM.BaseField.Slots
open Finset
noncomputable section

variable {α Z : Type} {N : ℕ} {a b u : ℝ}
  {q : α → ℝ} {z : Z → α → ℝ}

structure Tracks (N : ℕ) (a b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ) : Prop where
  positive : 0 < u
  low : a ≤ b
  high : b ≤ a+u
  scores : ∀ i v, a ≤ score q z v i ∧ score q z v i ≤ a + (N:ℝ)*u

namespace Tracks
variable (h : Tracks N a b u q z)
include h

theorem slots (i : α) (v : Z × Bool) :
    b + (signature N b u q z i v : ℝ) * u - u ≤ score q z v i ∧
    score q z v i ≤ b + (signature N b u q z i v : ℝ) * u :=
  quantized h.positive.le h.low h.high (h.scores i v).1 (h.scores i v).2

theorem coordinate (i j : α) (v : Z × Bool) :
    |score q z v i - score q z v j| ≤
      u * (|(signature N b u q z i v : ℝ) - (signature N b u q z j v : ℝ)| + 1) := by
  let d := (signature N b u q z i v : ℝ) - (signature N b u q z j v : ℝ)
  rw [abs_le]
  constructor <;> linarith only [h.slots i v, h.slots j v,
    mul_le_mul_of_nonneg_left (le_abs_self d) h.positive.le,
    mul_le_mul_of_nonneg_left (neg_le_abs d) h.positive.le]

theorem signed_field (i j : α) (w : Z) :
    ∃ v : Z × Bool, |z w i - z w j| ≤
      u * (|(signature N b u q z i v : ℝ) - (signature N b u q z j v : ℝ)| + 1) := by
  have hp := h.coordinate i j (w,true)
  have hm := h.coordinate i j (w,false)
  simp only [score,ite_true,Bool.false_eq_true,ite_false,Pi.add_apply,Pi.sub_apply] at hp hm
  rcases le_total |q i + z w i - (q j + z w j)| |q i - z w i - (q j - z w j)| with h' | h'
  · refine ⟨(w,false), le_trans ?_ hm⟩
    rw [abs_le]
    have h₁ := abs_le.mp h'
    have h₂ := abs_le.mp (le_refl |q i - z w i - (q j - z w j)|)
    constructor <;> linarith only [h₁,h₂]
  · refine ⟨(w,true), le_trans ?_ hp⟩
    rw [abs_le]
    have h₁ := abs_le.mp h'
    have h₂ := abs_le.mp (le_refl |q i + z w i - (q j + z w j)|)
    constructor <;> linarith only [h₁,h₂]

theorem tile {P : ℝ} (hP : 0 ≤ P) {D : α → α → ℝ}
    (hd : ∀ i j, ∃ w, D i j ≤ P * |z w i - z w j|) (i j : α)
    (he : signature N b u q z i = signature N b u q z j) : D i j ≤ P * u := by
  obtain ⟨w,hw⟩ := hd i j
  obtain ⟨v,hv⟩ := h.signed_field i j w
  rw [he,sub_self,abs_zero,zero_add,mul_one] at hv
  exact hw.trans (mul_le_mul_of_nonneg_left hv hP)

def pairFeature (N : ℕ) (b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ)
    (run : α → Bool) (i : α) : Option (Z × Bool) → ℕ
  | none => if run i then 1 else 0
  | some v => signature N b u q z i v

omit h in
private theorem discrete_gap {x y : ℕ} (h : x ≠ y) : 1 ≤ |(x:ℝ) - y| := by
  rcases lt_or_gt_of_ne h with hl | hl
  · have hc : (x:ℝ) + 1 ≤ (y:ℝ) := by exact_mod_cast hl
    exact le_trans (by linarith only [hc]) (neg_le_abs _)
  · have hc : (y:ℝ) + 1 ≤ (x:ℝ) := by exact_mod_cast hl
    exact le_trans (by linarith only [hc]) (le_abs_self _)

/-- Use the actual signed slots and one additional bit to distinguish
tiles lying in different runs. This covers the enlarged distance
between distinct tiles, including both tile diameter allowances. -/
theorem pair_distance {P : ℝ} (hP : 0 ≤ P) {D : α → α → ℝ}
    (hd : ∀ i j, ∃ w, D i j ≤ P * |z w i - z w j|)
    (run : α → Bool) (i j : α)
    (he : (run i, signature N b u q z i) ≠ (run j, signature N b u q z j)) :
    ∃ v, D i j + 2 * P * u ≤ 4 * P * u *
      |(pairFeature N b u q z run i v : ℝ) - (pairFeature N b u q z run j v : ℝ)| := by
  let F := pairFeature N b u q z run
  have hdiff : ∃ w, F i w ≠ F j w := by
    by_contra! he'
    apply he
    apply Prod.ext
    · have hc := he' none
      simp only [F,pairFeature] at hc
      cases hi : run i <;> cases hj : run j <;> simp [hi,hj] at hc ⊢
    · exact funext fun v => he' (some v)
  obtain ⟨v₀,h₀⟩ := hdiff
  have hn := mul_nonneg hP h.positive.le
  obtain ⟨w,hw⟩ := hd i j
  obtain ⟨v,hv⟩ := h.signed_field i j w
  have h₁ := hw.trans (mul_le_mul_of_nonneg_left hv hP)
  by_cases hc : F i (some v) = F j (some v)
  · change signature N b u q z i v = signature N b u q z j v at hc
    rw [hc,sub_self,abs_zero,zero_add,mul_one] at h₁
    refine ⟨v₀, ?_⟩
    linarith only [h₁, hn, mul_le_mul_of_nonneg_left (discrete_gap h₀) hn]
  · refine ⟨some v, ?_⟩
    change signature N b u q z i v ≠ signature N b u q z j v at hc
    rw [pairFeature,pairFeature]
    linarith only [h₁, mul_le_mul_of_nonneg_left (discrete_gap hc) hn]

end Tracks

end
end SFM.BaseField.Slots
