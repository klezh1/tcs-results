module

public import SFM.BaseFieldSeparation
public import SFM.RepairLattice
import Mathlib.Tactic.Positivity

/-!
# Primary profile identities and the number of breakpoints

The field has only two possible raw values outside its open transition.
At every fold it therefore has at most two values there. We count the
distinct position and field pairs before evaluating the profile.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Widths Folds Repair
noncomputable section

variable {α : Type} [Fintype α] {μ : α → α → ℝ} {A ε ζ : ℝ} {n k : ℕ}

theorem offset_lattice {x : ℝ} (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hx : 0 ≤ x) (hx' : x ≤ span ζ n) (hk : k ≤ n) :
    aligned 0 (ζ / 2) (offset ε ζ n x k) := by
  obtain ⟨ht,ht'⟩ := walk_range he hε hζ hx hx' hk
  obtain ⟨j,_,hj⟩ := ramp_lattice he hε hζ ht ht'
  refine ⟨2 * (j:ℤ) - 2 ^ (n-k), ?_⟩
  rw [offset, folded, ite_eq_left hk, hj, span]
  push_cast
  ring

theorem direction_grid (q : α → ℝ) {v : α → ℝ}
    (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ span ζ n) (hk : k ≤ n)
    {o a : ℝ} (ha : aligned o (ζ/2) a) (hq : ∀ i, aligned o (ζ/2) (q i)) (m : ℕ) :
    ∃ R, Mesh R a (ζ/2) m ∧ Grid R q (angle ε ζ n v k) ∧
      ∀ y ∈ R, a < y → y ≤ tick a (ζ/2) m → levelGap R y = ζ/2 := by
  obtain ⟨R,hm,hg,hg'⟩ := common_mesh q (fun _ : Unit => angle ε ζ n v k)
    (half_pos hζ) ha m hq (fun _ i => offset_lattice he hε hζ (hv i).1 (hv i).2 hk)
  exact ⟨R,hm,hg (),hg'⟩

theorem pair_count (q : α → ℝ) {v : α → ℝ} {a : ℝ}
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ a) (f : ℝ → ℝ) :
    (univ.image (fun i => (q i, f (v i)))).card ≤
      2 * (univ.image q).card + (univ.filter fun i => 0 < v i ∧ v i < a).card := by
  classical
  let E := univ.filter fun i => 0 < v i ∧ v i < a
  let U := univ.image q
  let P (i : α) := (q i, f (v i))
  have hs : univ.image P ⊆
      (U.image (fun x => (x,f 0)) ∪ U.image (fun x => (x,f a))) ∪ E.image P := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hu : q i ∈ U := mem_image_of_mem q hi
    rcases (hv i).1.eq_or_lt with h | h
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨_,hu, by simp [P,h]⟩))
    rcases (hv i).2.eq_or_lt with h' | h'
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,hu, by simp [P,h']⟩))
    exact mem_union_right _ (mem_image_of_mem P (mem_filter.mpr ⟨hi,h,h'⟩))
  have hh := (card_le_card hs).trans (card_union_le _ _)
  rw [two_mul]
  exact hh.trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le)

theorem change_count (q φ : α → ℝ) :
    (changes q φ).card ≤ 2 * (univ.image (fun i => (q i, φ i))).card := by
  let E := univ.image (fun i => (q i, φ i))
  have hp : levels (q + φ) = E.image (fun z => z.1 + z.2) := by
    unfold E
    rw [image_image]
    rfl
  have hm : levels (q - φ) = E.image (fun z => z.1 - z.2) := by
    unfold E
    rw [image_image]
    rfl
  rw [changes, hp, hm, two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem fold_breakpoints (S : Stratum μ (span ζ n) A) (q : α → ℝ)
    (hζ : 0 < ζ) (hA : 0 < A) (ε : ℝ) (k : ℕ) (z : RampSlot (Fintype.card α)) :
    A * ((changes q (angle ε ζ n (S.raw z) k)).card : ℝ) ≤
      4 * A * ((univ.image q).card : ℝ) +
      4 * bins (Fintype.card α) * (Fintype.card α : ℝ) := by
  let F := angle ε ζ n (S.raw z) k
  have hp := pair_count q (S.raw_range (span_pos hζ n).le z) (fun x => offset ε ζ n x k)
  have hc := (change_count q F).trans (Nat.mul_le_mul_left _ hp)
  have hs := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hc) hA.le
  push_cast at hs
  linarith only [hs, S.raw_sparse (span_pos hζ n).le hA z]

/-- Exact measurement over all scale, clipped-coordinate, bin and fold
indices. The position field contributes zero. -/
theorem primary_width [DecidableEq α] (S : Bank μ A ζ n) (q : α → ℝ)
    (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    {f : Finset α → ℝ} (hf : f ∅ = 0)
    (R : Fin (n+1) → RampSlot (Fintype.card α) → ℕ → Finset ℝ)
    (hg : ∀ j z k, k ≤ j.val → Grid (R j z k) q (angle ε ζ j.val ((S j).raw z) k)) :
    (∑ z, centeredWidth f q (primaryMap S ε q z)) =
      ∑ j : Fin (n+1), ∑ z : RampSlot (Fintype.card α), ∑ k ∈ range (j.val+1),
        ∑ t ∈ R j z k, levelGap (R j z k) t *
          profile f q (angle ε ζ j.val ((S j).raw z) k) t := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, primaryMap, positions_width hf, zero_add]
  refine sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
  exact (angle_full he hε hζ ((S j).raw_range (span_pos hζ j.val).le z) hf q (R j z)
    (hg j z)).symm

end
end SFM.BaseField
