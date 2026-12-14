module

public import JRP.Invoice

/-!
Averaging over the paths of the radix tree converts the score before
the random probe into the number of physical service dates in a test.
-/

@[expose] public section
namespace JRP
open Finset
open scoped Classical
noncomputable section

/-- A uniform choice of a child restores the uniform path distribution. -/
theorem path_sum {D a r : ℕ} (hr : r ≤ D) (f : Seq → ℕ) :
    a * (∑ x ∈ paths D a, f x) =
      ∑ x ∈ paths D a, ∑ c ∈ range a, f (child x r c) :=
  fibre_count (n := D+1) (j := r-1) (w := fun _ => a) (by omega) f

/-- Sum the disjoint sectors and average over the coordinate that branches. -/
theorem trial_bill {m B a q : ℕ} {F : Rule}
    (hB : 2 ≤ B) (hm : 0 < m)
    (hF : IsSel q (horizon (dom m B) a) F)
    {t : Seq × Seq} (ht : t ∈ trials m B) :
    a * (∑ x ∈ paths (dom m B) a, value m B q (along (dom m B) a x F) t)
      ≤ ∑ x ∈ paths (dom m B) a, (bill q F (sample m B a x t)).card := by
  rw [path_sum (valid_trial hB ht).1]
  exact sum_le_sum fun _ hx => bill_lower hB hm hF hx ht

theorem scale_ok {q : ℕ} (hq : 2 ≤ q) : 2 ≤ (2*q)^5 := by
  have hp : 0 < (2*q)^4 := by positivity
  have he : 2 * (2*q)^4 ≤ (2*q)^5 := by
    rw [pow_succ (2*q) 4, mul_comm ((2*q)^4)]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- The total number of distinct physical service dates forced by the tests. -/
theorem physical_lower {a q : ℕ} {F : Rule} (hq : 2 ≤ q)
    (hF : IsSel q (horizon (dom (2*q) ((2*q)^5)) a) F) :
    let m := 2*q
    let B := m^5
    a * q * (samples m B a).card ≤
      5 * ∑ s ∈ samples m B a, (bill q F (sample m B a s.1 s.2)).card := by
  intro m B
  let D := dom m B
  have hl (x : Seq) (hx : x ∈ paths D a) :
      q * (trials m B).card ≤
        5 * ∑ t ∈ trials m B, value m B q (along D a x F) t :=
    selector_lower hq (along_sel hx hF)
  have hs := sum_le_sum (s := paths D a) hl
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum, sum_comm] at hs
  have hb : 2 ≤ B := scale_ok hq
  have hc := sum_le_sum (s := trials m B) fun t ht =>
    trial_bill hb (show 0 < m by unfold m; omega) hF ht
  rw [← mul_sum] at hc
  unfold samples
  rw [card_product, sum_product_right]
  calc
    _ = a * ((paths D a).card * (q * (trials m B).card)) := by unfold D; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs
    _ = 5 * (a * ∑ t ∈ trials m B, ∑ x ∈ paths D a,
        value m B q (along D a x F) t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 5 hc

end
end JRP
