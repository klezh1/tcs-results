module

public import SFM.FrozenBankFar
import Mathlib.Tactic.Positivity

/-!
# One primary family with an immutable unmarked part

A slot selects an extended birth coordinate or one of the two fresh
orientations. The choice of orientation, threshold index and coordinate
index is fixed before choosing a reset.
-/

@[expose] public section
namespace SFM.BaseField.Frozen
open Finset
noncomputable section

abbrev Code (n : ℕ) := Option Bool × Port n

theorem fits (n : ℕ) : Fintype.card (Code n) ≤ Fintype.card (RampSlot n) := by
  have h : 3 * (2 * count n) ≤ 2 * bins n := by unfold count bins; omega
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_bool,
    show Fintype.card (Port n) = Fintype.card (Sparse.Slot n) * (2 * count n) by
      rw [Fintype.card_prod,Fintype.card_fin],
    show Fintype.card (RampSlot n) = Fintype.card (Sparse.Slot n) * (2 * bins n) by
      rw [Fintype.card_prod,Fintype.card_fin]]
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ h

theorem decoder (n : ℕ) : ∃ f : RampSlot n → Code n, Function.Surjective f := by
  let e := Classical.choice (Function.Embedding.nonempty_of_card_le (fits n))
  have hp := count_pos n
  have hl : 0 < Sparse.levels n := by unfold Sparse.levels; positivity
  let : Nonempty (Code n) :=
    ⟨(none,(⟨0,hl⟩,⟨0,by positivity⟩),⟨0,by positivity⟩)⟩
  exact ⟨Function.invFun e, (Function.leftInverse_invFun e.injective).surjective⟩

variable {α : Type*} [Fintype α] [DecidableEq α]
    {ν μ : α → α → ℝ} {Z : Finset α} {a A : ℝ}

local notation "N" => Fintype.card α

def Seed.record (S : Seed ν a A) : Code N → α → ℝ
  | (none,z),i => ramp a A (S.t z) (S.x z i)
  | (some _,_),_ => 0

namespace Transfer

variable (H : Transfer ν μ Z) (S : Seed ν a A) (F : Seed μ a A)

def coord : Code N → α → ℝ
  | (none,z) => H.extend a (S.x z)
  | (some b,z) => H.fresh a b (F.t z) (F.x z)

def threshold : Code N → ℝ
  | (none,z) => S.t z
  | (some _,_) => step N a

theorem coord_range (ha : 0 < a) (z : Code N) (i : α) :
    0 ≤ H.coord S F z i ∧ H.coord S F z i ≤ 2*a := by
  rcases z with ⟨_|b,z⟩
  · exact H.range ha.le (fun k ↦ (S.range z k).1) i
  · exact H.fresh_range ha _ _ _ _

theorem coord_lip (z : Code N) (i j : α) :
    |H.coord S F z i - H.coord S F z j| ≤ μ i j := by
  rcases z with ⟨_|b,z⟩
  · exact H.lip a _ _ _
  · exact H.fresh_lip a _ _ (F.lip z) _ _

theorem same (ha : 0 < a) (hA : 2 * (bins N : ℝ) ≤ A)
    (z : Code N) {i : α} (hi : i ∉ Z) :
    ramp a A (threshold S z) (H.coord S F z i) = S.record z i := by
  rcases z with ⟨_|b,z⟩
  · exact congrArg (ramp a A (S.t z))
      (H.fixed (fun k ↦ (S.range z k).2) (S.lip z) hi)
  · apply ramp_left ha.le (enough hA).le
    exact (H.fresh_zero ha b (F.t z) (F.x z) hi).le.trans (step_pos N ha).le

theorem coord_sparse (ha : 0 < a) (hA : 2 * (bins N : ℝ) ≤ A)
    (hz : A * (Z.card : ℝ) ≤ N) (z : Code N) :
    A * ((transition (H.coord S F z) (threshold S z) (a/A)).card : ℝ) ≤
      2 * bins N * (N : ℝ) := by
  have hp := enough hA
  have hb : 2 * (count N : ℝ) ≤ bins N := by exact_mod_cast count_le N
  have hn : 1 ≤ (bins N : ℝ) := Nat.one_le_cast.mpr (bins_pos N)
  have hN := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) N)
  rcases z with ⟨_|b,z⟩
  · have hc := grow (fun i hi ↦ H.fixed (fun k ↦ (S.range z k).2) (S.lip z) hi)
      (S.t z) (a/A)
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hp.le).trans
    rw [Nat.cast_add,mul_add]
    linarith only [S.sparse z,hz,hN,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) N)]
  · have hc : transition (H.fresh a b (F.t z) (F.x z)) (step N a) (a/A) ⊆ Z := by
      intro i hi
      by_contra hn
      have ht := (mem_filter.mp hi).2.1
      rw [H.fresh_zero ha _ _ _ hn] at ht
      exact (step_pos N ha).not_gt ht
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hc)) hp.le).trans
    linarith only [hz,hN,Nat.cast_nonneg (α := ℝ) N]

private theorem slide (ha : 0 < a) (hA : 2 * (bins N : ℝ) ≤ A)
    (z : Port N) {i j p q : α} (hp : p ∉ Z) (hq : q ∉ Z)
    (hi : H.dist i = μ i p) (hj : H.dist j = μ j q)
    (di : H.dist i ≤ radius N a A) (dj : H.dist j ≤ radius N a A)
    (h : gap a A (a/count N) (S.t z) (S.x z p) (S.x z q)) :
    gap a A (step N a) (S.t z) (H.extend a (S.x z) i) (H.extend a (S.x z) j) := by
  have hc := H.close (fun k ↦ (S.range z k).2) (S.lip z) hp hi
  have hd := H.close (fun k ↦ (S.range z k).2) (S.lip z) hq hj
  exact ⟨by linarith only [(abs_sub_le_iff.mp hc).1,di,margin ha hA,h.1],
    by linarith only [(abs_sub_le_iff.mp hd).2,dj,margin ha hA,h.2]⟩

theorem coord_witness (ha : 0 < a) (hA : 2 * (bins N : ℝ) ≤ A)
    (i j : α) (hij : a ≤ μ i j) :
    ∃ z, across a A (step N a) (threshold S z) (H.coord S F z) i j := by
  by_cases h : radius N a A ≤ H.dist i ∨ radius N a A ≤ H.dist j
  · obtain ⟨b,z,hz⟩ := H.far_pair ha hA F hij h
    exact ⟨(some b,z),hz⟩
  push Not at h
  obtain ⟨p,hp,hi⟩ := H.nearest i
  obtain ⟨q,hq,hj⟩ := H.nearest j
  have he := H.near hp hq hi hj hij ((add_le_add h.1.le h.2.le).trans (radius_pair ha hA))
  obtain ⟨z,hz|hz⟩ := S.witness p q he
  · exact ⟨(none,z),Or.inl (H.slide S ha hA z hp hq hi hj h.1.le h.2.le hz)⟩
  · exact ⟨(none,z),Or.inr (H.slide S ha hA z hq hp hj hi h.2.le h.1.le hz)⟩

end Transfer
end
end SFM.BaseField.Frozen
