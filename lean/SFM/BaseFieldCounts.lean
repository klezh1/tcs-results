module

public import SFM.BaseFieldSignature
import Mathlib.Tactic.Positivity

/-!
# The total slot count and its range on a window

The count depends only on threshold comparisons. The contribution
of each signed coordinate is within two mesh steps of twice the
position after a common translation. Consequently an inversion of
counts with respect to the original order loses at most one mesh
step, and the number of occupied counts depends on the local span.
-/

@[expose] public section
namespace SFM.BaseField.Slots
open Finset
noncomputable section

variable {α Z : Type} [Fintype α] [DecidableEq α] [Fintype Z] {N : ℕ}
  {a b u h : ℝ} {q : α → ℝ} {z : Z → α → ℝ}

def tally (N : ℕ) (b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ) :=
  CountSort.count (masks N b u q z)

def mult (Z : Type) [Fintype Z] := (Fintype.card Z : ℝ)

theorem mult_ge (Z : Type) [Fintype Z] [Nonempty Z] : 1 ≤ mult Z := by
  unfold mult
  exact_mod_cast (show 1 ≤ Fintype.card Z from Fintype.card_pos)

namespace Tracks
variable (t : Tracks N a b u q z)
include t

theorem quantized_sum (i : α) :
    2 * mult Z * (q i - b) ≤ u * tally N b u q z i ∧
    u * tally N b u q z i ≤ 2 * mult Z * (q i - b + u) := by
  let T (w : Z) : ℝ := u * (↑(index N b u (q i + z w i)) + ↑(index N b u (q i - z w i)))
  have h (w : Z) : 2 * (q i - b) ≤ T w ∧ T w ≤ 2 * (q i - b + u) := by
    have h₁ := t.slots i (w,true)
    have h₂ := t.slots i (w,false)
    simp only [signature,score,ite_true,Pi.add_apply,Bool.false_eq_true,ite_false,Pi.sub_apply]
      at h₁ h₂
    unfold T
    constructor <;> linarith only [h₁,h₂]
  have hl := sum_le_sum (s := univ) fun w _ => (h w).1
  have hr := sum_le_sum (s := univ) fun w _ => (h w).2
  rw [sum_const, card_univ,nsmul_eq_mul] at hl hr
  rw [tally,count_eq,Nat.cast_sum,mul_sum]
  simp only [Nat.cast_add]
  change 2 * mult Z * (q i - b) ≤ ∑ w, T w ∧
    ∑ w, T w ≤ 2 * mult Z * (q i - b + u)
  unfold mult
  constructor <;> linarith only [hl,hr]

theorem difference (i j : α) :
    u * ((tally N b u q z i : ℝ) - tally N b u q z j) ≤
      2 * mult Z * (q i - q j + u) := by
  linarith only [(t.quantized_sum i).2, (t.quantized_sum j).1]

variable [Nonempty Z]

theorem inverted {i j : α} (hc : tally N b u q z i ≤ tally N b u q z j) :
    q i - q j ≤ u := by
  have hp : 0 < mult Z := zero_lt_one.trans_le (mult_ge Z)
  apply le_of_mul_le_mul_left _ hp
  linarith only [t.difference j i, mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr hc) t.positive.le]

theorem count_span {i j : α} (hc : tally N b u q z i = tally N b u q z j) :
    |q i - q j| ≤ u :=
  abs_sub_le_iff.mpr ⟨t.inverted hc.le, t.inverted hc.ge⟩

theorem count_diameter (hh : u ≤ h) (hq : ∀ i j, q i - q j ≤ 2 * h) (i j : α) :
    u * |(tally N b u q z i : ℝ) - tally N b u q z j| ≤ 6 * mult Z * h := by
  have hd (x y : α) : u * ((tally N b u q z x : ℝ) - tally N b u q z y) ≤
      6 * mult Z * h := by
    have h₁ : q x - q y + u ≤ 3 * h := by linarith only [hq x y,hh]
    linarith only [t.difference x y,
      mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans (mult_ge Z))]
  conv_lhs => lhs; rw [← abs_of_nonneg t.positive.le]
  rw [← abs_mul,abs_le]
  constructor <;> linarith only [hd i j,hd j i]

theorem group_count (hh : u ≤ h) (hq : ∀ i j, q i - q j ≤ 2 * h) :
    ((univ.image (tally N b u q z)).card : ℝ) ≤ 7 * mult Z * (h / u) := by
  let C := tally N b u q z
  have hu := t.positive
  have hm := mult_ge Z
  rw [← mul_div_assoc, le_div_iff₀ hu]
  rcases isEmpty_or_nonempty α with hα | hα
  · simp only [Finset.univ_eq_empty, image_empty, card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hm)) (hu.le.trans hh)
  obtain ⟨i,_,hi⟩ := exists_min_image univ C univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ C univ_nonempty
  have hs : univ.image C ⊆ Icc (C i) (C j) := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨hi x hx,hj x hx⟩
  have h₁ := card_le_card hs
  rw [Nat.card_Icc] at h₁
  have h₂ := (Nat.cast_le (α := ℝ)).mpr h₁
  rw [Nat.cast_sub ((hi j (mem_univ _)).trans (Nat.le_succ _)),Nat.cast_succ] at h₂
  change ((univ.image C).card:ℝ) * u ≤ _
  have h₃ : u * ((C j : ℝ) - C i) ≤ 6 * mult Z * h :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hu.le).trans (t.count_diameter hh hq j i)
  linarith only [h₃, mul_le_mul_of_nonneg_right h₂ hu.le, hh,
    le_mul_of_one_le_left (hu.le.trans hh) hm]

theorem group_list {ι : Type} [DecidableEq ι] (l : List ι) (hl : l.Nodup)
    (anchor : ι → α)
    (hd : ∀ i ∈ l, ∀ j ∈ l, tally N b u q z (anchor i) = tally N b u q z (anchor j) → i = j)
    (hh : u ≤ h) (hq : ∀ i j, q i - q j ≤ 2 * h) :
    (l.length : ℝ) ≤ 7 * mult Z * (h/u) := by
  apply le_trans _ (t.group_count hh hq)
  rw [← List.toFinset_card_of_nodup hl,Nat.cast_le]
  apply card_le_card_of_injOn (fun i => tally N b u q z (anchor i))
  · exact fun _ _ => mem_image_of_mem _ (mem_univ _)
  · exact fun i hi j hj => hd i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj)

end Tracks
end
end SFM.BaseField.Slots
