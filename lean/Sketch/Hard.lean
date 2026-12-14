module

public import Sketch.Pool
public import Sketch.Protocol

/-!
From an exponential moment estimate to a fixed, hard rank and test set.
Here the budget is 2^J on K²J elements.
-/

@[expose] public section
namespace Sketch.Lower
open Finset
open scoped Classical
noncomputable section

theorem from_moment {J K : ℕ} (hj : 1 ≤ J) (hk : 1 ≤ K)
    (moment : ∀ X : Finset (Point (K*J) K), X.card = K*J →
      (∑ l : Label (K*J) K, (2:ℕ) ^ (X ∩ marked l).card) ≤
        Fintype.card (Label (K*J) K) * 4^J)
    {D : ℚ} (hd : 0 ≤ D) (hsmall : 6*D < K)
    {α : Type} [Fintype α] [Nonempty α]
    (P : α → Learner (Point (K*J) K)) :
    ∃ r : Finset (Point (K*J) K) → ℕ, IsRank r ∧
      ∃ S, 3 * (Successful P r (2^J) D S).card < 2 * Fintype.card α := by
  let _ : NeZero K := ⟨Nat.ne_of_gt hk⟩
  let m := K*J
  let _ : Fintype (Point m K) :=
    ⟨Finset.univ ×ˢ Finset.univ, fun x => by simp⟩
  let r := plain (ι := Point m K) m
  let h := fun l : Label m K => pool m (6*J) (marked l)
  have hcard : m ≤ Fintype.card (Point m K) := by
    change m ≤ ((univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin K))).card
    rw [card_product, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ hk
  have hrare : ∀ X, 4 * 2^J * (univ.filter fun l => h l X ≠ r X).card ≤
      Fintype.card (Label m K) := by
    intro X
    obtain ⟨Y,hy,hs⟩ := changed_subset hcard X
    let Z := univ.filter fun l => h l X ≠ r X
    have aux : Z.card * 2^(6*J) ≤ Fintype.card (Label m K) * 4^J := by
      calc
        Z.card * 2^(6*J) = ∑ _l ∈ Z, (2:ℕ) ^ (6*J) := by simp
        _ ≤ ∑ l ∈ Z, (2:ℕ) ^ (Y ∩ marked l).card := by
          apply sum_le_sum
          intro l hl
          have hx := (hs _ _ (mem_filter.mp hl).2).le
          have he : (fun a b : Point m K => Classical.propDecidable (a = b)) =
              (inferInstance : DecidableEq (Point m K)) := Subsingleton.elim _ _
          rw [he] at hx
          exact Nat.pow_le_pow_right (by decide) hx
        _ ≤ ∑ l, (2:ℕ) ^ (Y ∩ marked l).card :=
          sum_le_sum_of_subset (subset_univ _)
        _ ≤ _ := moment Y hy
    have hpow : 4 * 2^J * 4^J ≤ 2^(6*J) := by
      rw [show (4:ℕ)=2^2 from rfl, ← pow_mul, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    change 4 * 2^J * Z.card ≤ _
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^J by positivity)
    rw [mul_comm _ Z.card, mul_assoc]
    exact (Nat.mul_le_mul_left _ hpow).trans aux
  have hgap : ∀ l : Label m K, D * h l (marked l) < (r (marked l) : ℚ) := by
    intro l
    have hp : r (marked l) = m := by simp [r, plain, marked_card]
    have hh : h l (marked l) ≤ 6*J := by simp [h, pool]
    rw [hp]
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) hd).trans_lt ?_
    unfold m
    push_cast
    have hJ : 0 < (J:ℚ) := by exact_mod_cast hj
    linarith [mul_lt_mul_of_pos_right hsmall hJ]
  obtain ⟨l, ha | hb⟩ :=
    indistinguishable P r h marked (show 0 < 2^J by positivity) hd hrare hgap
  · exact ⟨r, plain_rank _, marked l, ha⟩
  · exact ⟨h l, pool_rank _ _ _, marked l, hb⟩

end
end Sketch.Lower
