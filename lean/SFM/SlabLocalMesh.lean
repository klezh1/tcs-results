module

public import SFM.SlabLocalUntreated
public import SFM.RepairDyadic

/-!
# Counting distinct rounded positions in the birth order

The proof counts mesh positions directly, including the two end bins.
The nearest-point estimate also applies to rounding downward onto the
shared dyadic grid.
-/

@[expose] public section
namespace SFM.SlabLocal.Birth
open Finset CenterUpdate Repair.Dyadic
open scoped Classical
noncomputable section

theorem count_separated (A : Finset ℝ) (a b ε : ℝ) (hab : a ≤ b+ε)
    (h : ∀ x ∈ A, a ≤ x ∧ x ≤ b)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x < y → x + ε ≤ y) :
    (A.card : ℝ) * ε ≤ b - a + ε := by
  induction A using Finset.strongInductionOn generalizing a with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|hn
    · simp only [card_empty,Nat.cast_zero,zero_mul]
      linarith only [hab]
    obtain ⟨x,hx,hmin⟩ := exists_min_image A id hn
    have hb (y : ℝ) (hy : y ∈ A.erase x) : x + ε ≤ y ∧ y ≤ b := by
      obtain ⟨hne,hy'⟩ := mem_erase.mp hy
      exact ⟨hs x hx y hy' (lt_of_le_of_ne (hmin _ hy') hne.symm),(h _ hy').2⟩
    have hc := ih _ (erase_ssubset hx) _ (add_le_add_left (h _ hx).2 ε) hb
      (fun t ht u hu => hs t (mem_of_mem_erase ht) u (mem_of_mem_erase hu))
    have he : (A.card : ℝ) = ((A.erase x).card : ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hx).symm
    rw [he]
    linarith only [hc,(h _ hx).1]

theorem point_separated (d : ℕ) {x y : ℝ} (h : point d x < point d y) :
    point d x + unit d ≤ point d y := by
  have hi : index d x < index d y := (Folds.tick_increasing 0 (unit_pos d)).lt_iff_lt.mp h
  have h' : (index d x : ℝ) + 1 ≤ (index d y : ℝ) := by exact_mod_cast hi
  simp only [point,Folds.tick,zero_add]
  linarith only [mul_le_mul_of_nonneg_right h' (unit_pos d).le]

namespace Line
variable {α : Type*} [Fintype α] (L : Line α)

def nearby (d : ℕ) (a : ℝ) :=
  (univ.filter fun i => |L.x i - a| ≤ 2*L.w).image fun i => point d (L.x i)

theorem count_nearby (d : ℕ) (a : ℝ) :
    ((L.nearby d a).card : ℝ) * unit d ≤ 4*L.w + 3*unit d := by
  have hc := count_separated (L.nearby d a) (a-2*L.w-unit d) (a+2*L.w+unit d)
    (unit d) (by linarith only [L.width,unit_pos d]) (by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      have hh := abs_le.mp (mem_filter.mp hi).2
      have he := abs_le.mp (point_close d _ (L.box i).1)
      constructor <;> linarith only [hh.1,hh.2,he.1,he.2])
    (by
      intro y hy z hz h
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      exact point_separated d h)
  linarith only [hc]

theorem angle_cover (d : ℕ) (R : ℝ) :
    univ.image (L.intervals.angle ∅ R L.x (point d)) ⊆
      (univ.image (fun z => point d (L.intervals.mid z))) ∪
      L.obstacles.biUnion (L.nearby d) := by
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  by_cases h : ∃ z, L.intervals.inside z i
  · obtain ⟨z,hz⟩ := h
    have hh : L.intervals.holds ∅ R i z := ⟨hz,by simp [Slabs.safe]⟩
    exact mem_union_left _ (mem_image.mpr
      ⟨z,mem_univ _,by rw [Slabs.angle,L.intervals.score_some hh]⟩)
  · have ht : L.intervals.tag ∅ R i = none := by
      cases he : L.intervals.tag ∅ R i with
      | none => rfl
      | some z => exact (h ⟨z,(L.intervals.tag_some.mp he).1⟩).elim
    obtain ⟨a,ha,hi⟩ := L.site (not_exists.mp h)
    rw [Slabs.angle,L.intervals.score_none ht]
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨a,ha,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩)

theorem count_angles (d : ℕ) (R : ℝ) (hd : 3 * unit d ≤ L.w) :
    ((univ.image (L.intervals.angle ∅ R L.x (point d))).card : ℝ) ≤
      2/L.w + 5 * (2*L.w + 160*L.g*Fintype.card α) / unit d := by
  refine (Nat.cast_le.mpr ((card_le_card (L.angle_cover d R)).trans
    (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  apply add_le_add
  · exact (Nat.cast_le.mpr (card_image_le.trans card_univ.le)).trans L.count_slots
  · have hb : ∀ a ∈ L.obstacles, ((L.nearby d a).card : ℝ) ≤ 5*L.w/unit d := by
      intro a _
      rw [le_div_iff₀ (unit_pos d)]
      linarith only [L.count_nearby d a,hd]
    refine (Slabs.count_biUnion _ _ hb).trans ?_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (unit_pos d).le
    linarith only [L.count_obstacles]

end Line
end
end SFM.SlabLocal.Birth
