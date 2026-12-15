module

public import SFM.BaseFieldPullback
public import SFM.BaseFieldProfile
public import SFM.RepairPrimary

/-!
# Counting primary readings after restriction

One position can occur with two plateau values. Every other position and
angle pair uses a representative strictly inside the transition interval.
-/

@[expose] public section
namespace SFM.BaseField.Windows
open Finset
noncomputable section

variable {V ι : Type} [Fintype V] [Fintype ι]
  {μ : V → V → ℝ} {n : ℕ} {A ζ : ℝ}

theorem pull_card (S : Bank μ A ζ n) (ε : ℝ) (e : ι → V) (q : ι → ℝ)
    (he : Function.Injective e) (hz : 0 < ζ) (hA : 0 < A)
    (d : Direction (Fintype.card V) n) :
    A * ((Repair.scorePairs q (pull S ε e d)).card : ℝ) ≤
      2*A*((univ.image q).card:ℝ) + 2*bins (Fintype.card V)*(Fintype.card V:ℝ) := by
  classical
  let v := (S d.1).raw d.2.1
  let a := span ζ d.1.val
  let D := univ.filter fun i => 0 < v i ∧ v i < a
  let D' := univ.filter fun i => 0 < v (e i) ∧ v (e i) < a
  have hd : D'.card ≤ D.card := by
    rw [← card_image_of_injective D' he]
    apply card_le_card
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  have hp : (Repair.scorePairs q (pull S ε e d)).card ≤ 2 * (univ.image q).card + D'.card :=
    pair_count q (v := v ∘ e) (a := a)
      (fun i => (S d.1).raw_range (span_pos hz _).le d.2.1 (e i))
      (fun x => offset ε ζ d.1.val x d.2.2.val)
  have ha := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr (hp.trans (Nat.add_le_add_left hd _))) hA.le
  have hs : A * (D.card : ℝ) ≤ 2*bins (Fintype.card V)*(Fintype.card V:ℝ) :=
    (S d.1).raw_sparse (span_pos hz _).le hA d.2.1
  push_cast at ha
  linarith only [ha,hs]

theorem pull_card_all (S : Bank μ A ζ n) (ε : ℝ) (e : ι → V) (q : V → ℝ)
    (hz : 0 < ζ) (hA : 0 < A) (d : Direction (Fintype.card V) n) :
    A * ((Repair.scorePairs (q ∘ e) (pull S ε e d)).card : ℝ) ≤
      2*A*((univ.image q).card:ℝ) + 2*bins (Fintype.card V)*(Fintype.card V:ℝ) := by
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) hA.le)
    (pull_card S ε id q Function.injective_id hz hA d)
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨e i,mem_univ _,rfl⟩

end
end SFM.BaseField.Windows
