module

public import JRP.OracleDefs

/-!
Finite independent choices of one ticket date per copy. Extending each
labeling by zero outside the job set makes a one-copy update a total map.
-/

@[expose] public section

namespace JRP.Oracle
open Finset
open scoped Classical
noncomputable section

theorem mem_labels {J : Finset Job} {l : Placement} :
    l ∈ labels J ↔ (∀ j ∈ J, l j ∈ j.1) ∧ ∀ j, j ∉ J → l j = 0 := by
  unfold labels
  constructor
  · intro hl
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
    constructor
    · intro j hj
      simpa only [dite_eq_left hj] using (mem_pi.mp hx j hj)
    · intro j hj
      simp only [dite_eq_right hj]
  · rintro ⟨h, hz⟩
    refine mem_image.mpr ⟨fun j _ => l j, mem_pi.mpr h, ?_⟩
    funext j
    by_cases hj : j ∈ J
    · simp only [dite_eq_left hj]
    · simp only [dite_eq_right hj, hz j hj]

theorem labels_nonempty {q r : ℕ} (hq : 2 ≤ q) : (labels (jobs q r)).Nonempty := by
  unfold labels
  apply Nonempty.image
  apply pi_nonempty.mpr
  intro j hj
  apply card_pos.mp
  rw [(mem_atoms.mp (mem_product.mp hj).1).2]
  omega

theorem label_ok {q r : ℕ} {l : Placement}
    (hl : l ∈ labels (jobs q r)) : eligible q r l := by
  intro j hj
  have h := (mem_labels.mp hl).1 j hj
  exact ⟨⟨l j, h, le_rfl⟩, ⟨l j, h, le_rfl⟩⟩

private theorem update_mem_labels {J : Finset Job} {l : Placement} {j : Job} {t : ℕ}
    (hl : l ∈ labels J) (hj : j ∈ J) (ht : t ∈ j.1) :
    Function.update l j t ∈ labels J := by
  obtain ⟨h, hz⟩ := mem_labels.mp hl
  apply mem_labels.mpr
  constructor
  · intro k hk
    by_cases hkj : k = j
    · subst k
      simpa only [Function.update_self] using ht
    · rw [Function.update_of_ne hkj]
      exact h k hk
  · intro k hk
    have hkj : k ≠ j := fun he => hk (he.symm ▸ hj)
    rw [Function.update_of_ne hkj]
    exact hz k hk

/-- Resampling one label preserves the uniform count. Exchange the current
label with the proposed date to obtain an involution on the product. -/
theorem label_fibre {J : Finset Job} {j : Job} (hj : j ∈ J) (f : Placement → ℕ) :
    j.1.card * (∑ l ∈ labels J, f l) =
      ∑ l ∈ labels J, ∑ t ∈ j.1, f (Function.update l j t) := by
  let S := labels J ×ˢ j.1
  let swap : Placement × ℕ → Placement × ℕ := fun p => (Function.update p.1 j p.2, p.1 j)
  have hs : ∀ p ∈ S, swap p ∈ S := by
    intro p hp
    obtain ⟨hl, ht⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨update_mem_labels hl hj ht, (mem_labels.mp hl).1 j hj⟩
  have hss : ∀ p ∈ S, swap (swap p) = p := by
    intro p _
    simp only [swap, Function.update_idem, Function.update_eq_self, Function.update_self]
  calc
    _ = ∑ p ∈ S, f p.1 := by
      simp only [S, sum_product_right, sum_const, Nat.nsmul_eq_mul]
    _ = ∑ p ∈ S, f (swap p).1 := by
      symm
      exact sum_nbij' swap swap hs hs hss hss (fun _ _ => rfl)
    _ = _ := sum_product (labels J) j.1 (fun p => f (swap p).1)

end
end JRP.Oracle
