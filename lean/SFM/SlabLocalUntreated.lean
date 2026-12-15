module

public import SFM.SlabLocalIntervals

/-!
# Localization of the untreated birth means

A mean farther than two nominal widths from every high-population bin
and from both ends lies between consecutive safe cuts. We count the
exceptional bins by summing their disjoint populations.
-/

@[expose] public section
namespace SFM.SlabLocal.Birth.Line
open Finset CenterUpdate
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] (L : Line α)

def heavy := (univ.image L.bin).filter fun j => ¬ L.good j

theorem mem_heavy {j : ℕ} : j ∈ L.heavy ↔ ¬ L.good j := by
  refine ⟨fun h => (mem_filter.mp h).2,fun hn => mem_filter.mpr ⟨?_,hn⟩⟩
  by_contra he
  have hempty : L.fiber j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact he (mem_image.mpr ⟨i,mem_univ i,(mem_filter.mp hi).2⟩)
  exact hn (by simp [good,hempty,L.width.le])

theorem count_heavy :
    (L.heavy.card : ℝ) * L.w ≤ 160 * L.g * Fintype.card α := by
  have hsum : (∑ j ∈ L.heavy, (L.fiber j).card) ≤ Fintype.card α := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_le_univ _
  calc
    _ = ∑ _j ∈ L.heavy, L.w := by simp
    _ ≤ ∑ j ∈ L.heavy, 160 * L.g * (L.fiber j).card := by
      exact sum_le_sum fun j hj => le_of_not_ge (L.mem_heavy.mp hj)
    _ = 160 * L.g * (↑(∑ j ∈ L.heavy, (L.fiber j).card) : ℝ) := by
      rw [Nat.cast_sum,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsum)
      (mul_nonneg (by norm_num) L.guard.le)

def obstacles : Finset ℝ :=
  insert 0 (insert 1 (L.heavy.image fun j : ℕ => (j : ℝ)*L.w))

theorem count_obstacles :
    (L.obstacles.card : ℝ) * L.w ≤ 2*L.w + 160*L.g*Fintype.card α := by
  have h : L.obstacles.card ≤ L.heavy.card + 1 + 1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right
      ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le _)) _)
  have hc : (L.obstacles.card : ℝ) ≤ L.heavy.card + 1 + (1 : ℝ) := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right hc L.width.le,L.count_heavy]

theorem away {i : α} (h : ∀ a ∈ L.obstacles, 2*L.w < |L.x i - a|) :
    ∃ z, L.intervals.inside z i := by
  have hl := h 0 (by simp [obstacles])
  have hu := h 1 (by simp [obstacles])
  rw [sub_zero,abs_of_nonneg (L.box i).1] at hl
  rw [abs_of_nonpos (sub_nonpos.mpr (L.box i).2)] at hu
  let j := L.bin i
  have hx : (j : ℝ)*L.w ≤ L.x i ∧ L.x i < ((j : ℝ)+1)*L.w := L.bounds i
  have hj : 2 ≤ j := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ 1 by
      exact_mod_cast Nat.le_of_lt_succ hn) L.width.le
    linarith only [hh,hl,hx.2]
  have hnear {m : ℕ} (h₁ : (j:ℝ)*L.w - L.w ≤ (m:ℝ)*L.w)
      (h₂ : (m:ℝ)*L.w ≤ (j:ℝ)*L.w + L.w) : L.good m := by
    by_contra hn
    have hm : (m:ℝ)*L.w ∈ L.obstacles :=
      mem_insert_of_mem (mem_insert_of_mem
        (mem_image.mpr ⟨m,L.mem_heavy.mpr hn,rfl⟩))
    apply (h _ hm).not_ge
    exact abs_le.mpr ⟨by linarith only [h₂,hx.1,L.width],
      by linarith only [h₁,hx.2]⟩
  have hg : L.good j := hnear (by linarith only [L.width]) (by linarith only [L.width])
  rcases le_total (L.cut j) (L.x i) with hi|hi
  · have hg' : L.good (j+1) := hnear
      (by linarith only [L.next_base j,L.width]) (L.next_base j).le
    have hz := (L.mem_slots (j := j)).mpr
      ⟨by omega,by linarith only [hu,hx.1],hg,hg'⟩
    exact ⟨⟨j,hz⟩,hi,by
      change L.x i ≤ L.cut (j+1)
      linarith only [hx.2,L.next_base j,(L.cut_bounds (j+1)).1]⟩
  · have hj' : j-1+1=j := by omega
    have he := L.next_base (j-1)
    rw [hj'] at he
    have hg' : L.good (j-1) := hnear (by linarith only [he])
      (by linarith only [he,L.width])
    have hz := (L.mem_slots (j := j-1)).mpr
      ⟨by omega,by linarith only [hu,hx.1,he,L.width],hg',by rw [hj']; exact hg⟩
    refine ⟨⟨j-1,hz⟩,?_,?_⟩
    · change L.cut (j-1) ≤ L.x i
      linarith only [hx.1,he,L.width,(L.cut_bounds (j-1)).2]
    · change L.x i ≤ L.cut (j-1+1)
      rw [hj']
      exact hi

theorem site {i : α} (h : ∀ z, ¬ L.intervals.inside z i) :
    ∃ a ∈ L.obstacles, |L.x i - a| ≤ 2 * L.w := by
  by_contra! hn
  obtain ⟨z,hz⟩ := L.away hn
  exact h z hz

end
end SFM.SlabLocal.Birth.Line
