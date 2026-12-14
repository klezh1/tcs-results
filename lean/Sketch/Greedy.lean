module

public import Sketch.Basic

/-!
A greedy price vector is tight on the accepted set and zero outside.
The extra function ℓ records how much of each target has been paid for,
including gains that were offered but declined.
-/

@[expose] public section
namespace Sketch
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} (f : Fee ι)

def inc (a : Vec ι) (i : ι) (u : ℚ) : Vec ι :=
  fun j => a j + if i = j then u else 0

theorem price_inc (a : Vec ι) (i : ι) (u : ℚ) (S : Finset ι) :
    price (inc a i u) S = price a S + if i ∈ S then u else 0 := by
  simp [price, inc, Finset.sum_add_distrib]

def gain (A : Finset ι) (i : ι) : ℚ := f.val (insert i A) - f.val A

theorem gain_nn (A : Finset ι) (i : ι) : 0 ≤ gain f A i :=
  sub_nonneg.mpr (f.mono (subset_insert _ _))

theorem gain_le {A B : Finset ι} (h : A ⊆ B) (i : ι) :
    gain f B i ≤ gain f A i := by
  have h₁ : insert i A ∪ B = insert i B := by rw [insert_union, union_eq_right.mpr h]
  have h₂ : A ⊆ insert i A ∩ B :=
    subset_inter (subset_insert _ _) h
  have h₃ := f.submod (insert i A) B
  rw [h₁] at h₃
  unfold gain
  linarith [f.mono h₂]

-- The target family keeps track of the original ground set as R shrinks.
structure Prefix (R A : Finset ι) (a : Vec ι) (ℓ : Finset ι → ℚ) (U : Family ι) : Prop where
  valid : Valid f a
  support : ∀ i, i ∉ A → a i = 0
  tight : price a A = f.val A
  fresh : ∀ i ∈ R, i ∉ A
  paid : ∀ S, 0 ≤ ℓ S
  accounts : ∀ S ∈ U, f.val S ≤ ℓ S + price a S + f.val (A ∪ (S ∩ R)) - f.val A

theorem prefix_empty (V : Finset ι) (U : Family ι) (hU : U ⊆ V.powerset) :
    Prefix f V ∅ 0 (fun _ => 0) U where
  valid := by
    refine ⟨fun i => le_rfl, fun S => ?_⟩
    have h := f.mono (empty_subset S)
    simpa [price, f.empty] using h
  support := by simp
  tight := by simp [price, f.empty]
  fresh := by simp
  paid := fun _ => le_rfl
  accounts := by
    intro S hS
    have h := mem_powerset.mp (hU hS)
    simp [price, inter_eq_left.mpr h, f.empty]

variable {f} {R A : Finset ι} {a : Vec ι} {ℓ : Finset ι → ℚ} {U : Family ι}

theorem Prefix.offer (h : Prefix f R A a ℓ U) (i : ι) :
    Valid f (inc a i (gain f A i)) := by
  refine ⟨?_, ?_⟩
  · intro j
    unfold inc
    split
    · exact add_nonneg (h.valid.1 j) (gain_nn _ _ _)
    · exact add_nonneg (h.valid.1 j) le_rfl
  · intro S
    rw [price_inc]
    split
    next hi =>
      have hp : price a S = price a (S ∩ A) := by
        apply (sum_subset (inter_subset_left (s₁ := S) (s₂ := A)) ?_).symm
        exact fun j hj hx => h.support j fun hjA => hx (mem_inter.mpr ⟨hj,hjA⟩)
      have hm : insert i A ⊆ S ∪ A := insert_subset (mem_union_left _ hi) subset_union_right
      unfold gain
      linarith [h.valid.2 (S ∩ A), f.mono hm, f.submod S A]
    next =>
      simpa using h.valid.2 S

theorem Prefix.take {i : ι} (h : Prefix f R A a ℓ U) (hi : i ∈ R)
    {U' : Family ι} (hU : U' ⊆ U) :
    Prefix f (R.erase i) (insert i A) (inc a i (gain f A i))
      (fun S => ℓ S + gain f A i) U' where
  valid := h.offer i
  support := by
    intro j hj
    simp only [mem_insert, not_or] at hj
    simp [inc, Ne.symm hj.1, h.support j hj.2]
  tight := by
    rw [price_inc, ite_eq_left (mem_insert_self i A)]
    have hh : price a (insert i A) = price a A := by
      simp [price, sum_insert (h.fresh _ hi), h.support i (h.fresh _ hi)]
    rw [hh, h.tight]
    unfold gain
    ring
  fresh := by
    intro j hj
    have hj' := mem_erase.mp hj
    simp [hj'.1, h.fresh j hj'.2]
  paid := fun S => add_nonneg (h.paid S) (gain_nn _ _ _)
  accounts := by
    intro S hS
    have h₁ : A ∪ (S ∩ R) ⊆ insert i A ∪ (S ∩ R.erase i) := by
      intro j hj
      rcases mem_union.mp hj with h₁ | h₁
      · exact mem_union_left _ (mem_insert_of_mem h₁)
      · by_cases e : j = i
        · exact mem_union_left _ (mem_insert.mpr (.inl e))
        · exact mem_union_right _ (mem_inter.mpr
            ⟨(mem_inter.mp h₁).1, mem_erase.mpr ⟨e, (mem_inter.mp h₁).2⟩⟩)
    have h₂ : price a S ≤ price (inc a i (gain f A i)) S := by
      rw [price_inc]
      split
      · exact le_add_of_nonneg_right (gain_nn _ _ _)
      · exact le_add_of_nonneg_right le_rfl
    unfold gain
    unfold gain at h₂
    linarith [h.accounts S (hU hS), f.mono h₁]

theorem Prefix.skip {i : ι} (h : Prefix f R A a ℓ U)
    {U' : Family ι} (hU : U' ⊆ U) :
    Prefix f (R.erase i) A a
      (fun S => ℓ S + if i ∈ S then gain f A i else 0) U' where
  valid := h.valid
  support := h.support
  tight := h.tight
  fresh := fun j hj => h.fresh j (mem_erase.mp hj).2
  paid := by
    intro S
    apply add_nonneg (h.paid S)
    split
    · exact gain_nn _ _ _
    · exact le_rfl
  accounts := by
    intro S hS
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      have h₁ : A ∪ (S ∩ R) ⊆ insert i (A ∪ (S ∩ R.erase i)) := by
        intro j hj
        by_cases e : j = i
        · exact mem_insert.mpr (.inl e)
        · simpa [e] using hj
      have h₂ := gain_le f (subset_union_left (s₁ := A) (s₂ := S ∩ R.erase i)) i
      unfold gain at h₂ ⊢
      linarith [f.mono h₁, h.accounts S (hU hS)]
    · have he : S ∩ R.erase i = S ∩ R := by
        ext j
        by_cases e : j = i
        · simp [e, hi]
        · simp [e]
      simpa [hi, he] using h.accounts S (hU hS)

end
end Sketch
