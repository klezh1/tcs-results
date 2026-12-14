module

public import JRP.Common

/-!
Finite counting on a product of integer intervals. All sequences are
extended by zero after the last coordinate.
-/

@[expose] public section

namespace JRP
open Finset
open scoped Classical
noncomputable section

theorem mem_box {n : ℕ} {w v : Seq} :
    v ∈ box n w ↔ (∀ i < n, v i < w i) ∧ ∀ i, n ≤ i → v i = 0 := by
  unfold box
  constructor
  · intro hv
    obtain ⟨x, _, rfl⟩ := mem_image.mp hv
    constructor
    · intro i hi
      simpa only [dite_eq_left hi] using (x ⟨i, hi⟩).isLt
    · intro i hi
      simp only [dite_eq_right (not_lt_of_ge hi)]
  · rintro ⟨h, hz⟩
    refine mem_image.mpr ⟨fun i => ⟨v i.val, h i.val i.isLt⟩, mem_univ _, ?_⟩
    funext i
    by_cases hi : i < n
    · simp only [dite_eq_left hi]
    · simp only [dite_eq_right hi, hz i (le_of_not_gt hi)]

theorem box_nonempty {n : ℕ} {w : Seq} (hw : ∀ i < n, 0 < w i) : (box n w).Nonempty :=
  ⟨fun _ => 0, mem_box.mpr ⟨hw, fun _ _ => rfl⟩⟩

theorem update_mem_box {n j t : ℕ} {w v : Seq} (hv : v ∈ box n w) (hj : j < n)
    (ht : t < w j) : Function.update v j t ∈ box n w := by
  obtain ⟨h, hz⟩ := mem_box.mp hv
  apply mem_box.mpr
  constructor
  · intro i hi
    by_cases hij : i = j
    · subst i
      simpa only [Function.update_self] using ht
    · rw [Function.update_of_ne hij]
      exact h i hi
  · intro i hi
    rw [Function.update_of_ne (ne_of_gt (lt_of_lt_of_le hj hi))]
    exact hz i hi

/-- Exchange coordinate `j` with an independent value from its range.
The exchange is an involution even when some interval is empty. -/
theorem fibre_count {n j : ℕ} {w : Seq} (hj : j < n) (f : Seq → ℕ) :
    w j * (∑ v ∈ box n w, f v) =
      ∑ v ∈ box n w, ∑ t ∈ range (w j), f (Function.update v j t) := by
  let S := box n w ×ˢ range (w j)
  let swap : Seq × ℕ → Seq × ℕ := fun p => (Function.update p.1 j p.2, p.1 j)
  have hs : ∀ p ∈ S, swap p ∈ S := by
    intro p hp
    obtain ⟨hv, ht⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨update_mem_box hv hj (mem_range.mp ht),
      mem_range.mpr ((mem_box.mp hv).1 j hj)⟩
  have hss : ∀ p ∈ S, swap (swap p) = p := by
    intro p _
    simp only [swap, Function.update_idem, Function.update_eq_self, Function.update_self]
  calc
    _ = ∑ p ∈ S, f p.1 := by
      simp only [S, sum_product_right, sum_const, card_range, Nat.nsmul_eq_mul]
    _ = ∑ p ∈ S, f (swap p).1 := by
      symm
      exact sum_nbij' swap swap hs hs hss hss (fun _ _ => rfl)
    _ = _ := sum_product (box n w) (range (w j)) (fun p => f (swap p).1)

/-- At most `a` values in each fibre have coordinate below `a`. -/
theorem box_tail {n j a : ℕ} {w : Seq} (hj : j < n) :
    w j * (∑ v ∈ box n w, ind (v j < a)) ≤ a * (box n w).card := by
  have h : (∑ t ∈ range (w j), ind (t < a)) ≤ a := by
    calc
      _ = ((range (w j)).filter (· < a)).card := by
        rw [card_filter]
        apply sum_congr rfl
        intro t _
        by_cases ht : t < a <;> simp [ind, ht]
      _ ≤ (range a).card := card_le_card fun _ ht => mem_range.mpr (mem_filter.mp ht).2
      _ = a := card_range a
  rw [fibre_count hj (fun v => ind (v j < a)), Nat.mul_comm a]
  simp only [Function.update_self, sum_const, Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_left _ h

end
end JRP
