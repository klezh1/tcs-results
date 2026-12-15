module

public import SFM.FrozenBankExtension
public import SFM.FrozenBankSeed
import Mathlib.Tactic.Positivity

/-!
# New thresholds that vanish off the marks

Take both signs of the displacement from a fresh threshold, keep the
positive part and cap at the distance to the unmarked set. For a pair
with one distant endpoint, use the sign positive at that endpoint.
This avoids losing another logarithm by a preliminary contraction.
-/

@[expose] public section
namespace SFM.BaseField.Frozen
open Finset
noncomputable section

def across {α : Type*} (a A r t : ℝ) (x : α → ℝ) (i j : α) :=
  gap a A r t (x i) (x j) ∨ gap a A r t (x j) (x i)

theorem across.symm {α : Type*} {a A r t : ℝ} {x : α → ℝ} {i j : α}
    (h : across a A r t x i j) : across a A r t x j i := Or.symm h

def orient (b : Bool) (t v : ℝ) := if b then v-t else t-v

variable {α : Type*} [Fintype α] [DecidableEq α]
    {ν μ : α → α → ℝ} {Z : Finset α} {a A : ℝ}
local notation "N" => Fintype.card α

namespace Transfer
variable (H : Transfer ν μ Z)

def fresh (a : ℝ) (b : Bool) (t : ℝ) (x : α → ℝ) (i : α) :=
  min (2*a) (min (H.dist i) (max 0 (orient b t (x i))))

theorem fresh_range (ha : 0 < a) (b : Bool) (t : ℝ) (x : α → ℝ) (i : α) :
    0 ≤ H.fresh a b t x i ∧ H.fresh a b t x i ≤ 2*a :=
  ⟨le_min (by positivity) (le_min (H.dist_nn i) (le_max_left _ _)),min_le_left _ _⟩

theorem fresh_zero (ha : 0 < a) (b : Bool) (t : ℝ) (x : α → ℝ) {i : α} (hi : i ∉ Z) :
    H.fresh a b t x i = 0 :=
  le_antisymm ((min_le_right _ _).trans ((min_le_left _ _).trans_eq (H.dist_eq hi)))
    (H.fresh_range ha _ _ _ _).1

theorem fresh_lip (a : ℝ) (b : Bool) (t : ℝ) {x : α → ℝ}
    (hx : ∀ i j, 2 * |x i - x j| ≤ μ i j) (i j : α) :
    |H.fresh a b t x i - H.fresh a b t x j| ≤ μ i j := by
  have hn : |(0:ℝ)-0| ≤ μ i j := by simpa only [sub_self, abs_zero] using Sparse.nn H.geo i j
  have hm : |2*a - 2*a| ≤ μ i j := by simpa only [sub_self,abs_zero] using Sparse.nn H.geo i j
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  refine max_le hm ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (H.dist_lip i j) ?_))
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  refine max_le hn ?_
  have h : |x i - x j| ≤ μ i j := by linarith only [hx i j,abs_nonneg (x i - x j)]
  cases b
  · simp only [orient,Bool.false_eq_true,ite_false,sub_sub_sub_cancel_left]
    rwa [abs_sub_comm]
  · simpa only [orient,ite_true,sub_sub_sub_cancel_right] using h

private theorem directed (ha : 0 < a) (hA : 2 * (bins N : ℝ) ≤ A)
    {x : α → ℝ} {t : ℝ} {i j : α} (b : Bool) (hi : orient b t (x i) ≤ 0)
    (hj : radius N a A ≤ orient b t (x j)) (hd : radius N a A ≤ H.dist j) :
    across a A (step N a) (step N a) (H.fresh a b t x) i j := by
  have he : H.fresh a b t x i = 0 := by
    unfold fresh
    rw [max_eq_left hi,min_eq_right (H.dist_nn i),min_eq_right (by positivity)]
  have hu : radius N a A ≤ 2*a := by linarith only [radius_pair ha hA,ha]
  have hl : radius N a A ≤ H.fresh a b t x j :=
    le_min hu (le_min hd (hj.trans (le_max_right _ _)))
  exact Or.inl ⟨by rw [he,zero_add],by unfold radius at hl; linarith only [hl]⟩

private theorem opposite (ha : 0 < a) (hA : 2 * (bins N : ℝ) ≤ A)
    {x : α → ℝ} {t : ℝ} {i j : α}
    (h : gap a A (a/count N) t (x i) (x j))
    (hd : radius N a A ≤ H.dist i ∨ radius N a A ≤ H.dist j) :
    ∃ b, across a A (step N a) (step N a) (H.fresh a b t x) i j := by
  have hp := step_pos N ha
  have hw : 0 < a / A := div_pos ha (enough hA)
  have hc : 0 < a / count N := div_pos ha (Nat.cast_pos.mpr (count_pos _))
  have hm := margin ha hA
  rcases hd with hd | hd
  · refine ⟨false,(H.directed ha hA (i := j) (j := i) false ?_ ?_ hd).symm⟩
    · change t - x j ≤ 0
      linarith only [h.2,hw,hc]
    · change radius N a A ≤ t - x i
      linarith only [h.1,hm,hp]
  · refine ⟨true,H.directed ha hA true ?_ ?_ hd⟩
    · change x i - t ≤ 0
      linarith only [h.1,hc]
    · change radius N a A ≤ x j - t
      linarith only [h.2,hm,hp,hw]

theorem far_pair (ha : 0 < a) (hA : 2 * (bins N : ℝ) ≤ A)
    (S : Seed μ a A) {i j : α} (hij : a ≤ μ i j)
    (hd : radius N a A ≤ H.dist i ∨ radius N a A ≤ H.dist j) :
    ∃ b z, across a A (step N a) (step N a) (H.fresh a b (S.t z) (S.x z)) i j := by
  obtain ⟨z,hz|hz⟩ := S.witness i j (by linarith only [ha,hij])
  · obtain ⟨b,hb⟩ := H.opposite ha hA (x := S.x z) hz hd
    exact ⟨b,z,hb⟩
  · obtain ⟨b,hb⟩ := H.opposite ha hA (x := S.x z) hz hd.symm
    exact ⟨b,z,hb.symm⟩

end Transfer
end
end SFM.BaseField.Frozen
