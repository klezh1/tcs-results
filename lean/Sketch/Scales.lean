module

public import Sketch.Basic

/-! Combining threshold covers at multiples of singleton prices. -/

@[expose] public section
namespace Sketch
open Finset
open scoped Classical
noncomputable section

variable {ι : Type}

private theorem scales_nonneg (f : Fee ι) (S : Finset ι) : 0 ≤ f.val S := by
  rw [← f.empty]
  exact f.mono (empty_subset S)

private theorem scales_singletons (f : Fee ι) (S : Finset ι) :
    f.val S ≤ ∑ i ∈ S, f.val {i} := by
  induction S using Finset.induction_on with
  | empty => simp [f.empty]
  | @insert i S hi ih =>
    rw [sum_insert hi]
    have h := f.submod {i} S
    rw [singleton_union] at h
    linarith [scales_nonneg f ({i} ∩ S)]

/-- The first multiple of a largest singleton reaching a positive set price
is smaller than twice that price. -/
private theorem singleton_multiple (f : Fee ι) (S : Finset ι) (hS : 0 < f.val S) :
    ∃ i ∈ S, ∃ j ∈ Icc 1 S.card,
      f.val S ≤ (j : ℚ) * f.val {i} ∧ (j : ℚ) * f.val {i} < 2 * f.val S := by
  have hne : S.Nonempty := by
    apply ne_empty_iff_nonempty.mp
    intro he
    rw [he, f.empty] at hS
    exact lt_irrefl _ hS
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun x => f.val {x}) hne
  have hcard : f.val S ≤ (S.card : ℚ) * f.val {i} := by
    refine (scales_singletons f S).trans ?_
    simpa only [nsmul_eq_mul] using
      sum_le_card_nsmul S (fun x => f.val {x}) (f.val {i}) hmax
  have hex : ∃ j : ℕ, f.val S ≤ (j : ℚ) * f.val {i} := ⟨S.card, hcard⟩
  have hle := Nat.find_min' hex hcard
  have hhit := Nat.find_spec hex
  cases e : Nat.find hex with
  | zero =>
    rw [e, Nat.cast_zero, zero_mul] at hhit
    exact (not_le.mpr hS hhit).elim
  | succ j =>
    have hprev : (j : ℚ) * f.val {i} < f.val S :=
      lt_of_not_ge (Nat.find_min hex (by omega))
    rw [e] at hhit hle
    refine ⟨i, hi, j + 1, mem_Icc.mpr ⟨by omega, hle⟩, hhit, ?_⟩
    have hsing : f.val {i} ≤ f.val S := f.mono (singleton_subset_iff.mpr hi)
    rw [Nat.cast_add, Nat.cast_one]
    linarith

/-- At most one threshold cover per item and multiple, together with the zero vector,
suffices to approximate every subset of the ground set. -/
theorem combine_thresholds {ι : Type} (f : Fee ι) (V : Finset ι) (K : ℚ)
    (hK : 1 ≤ K) (M : ℕ)
    (one : ∀ T : ℚ, 0 < T → ∃ C : Finset (Vec ι), C.card ≤ M ∧
      (∀ a ∈ C, Valid f a) ∧ ∀ S ⊆ V, Covers f K T C S) :
    ∃ C : Finset (Vec ι), C.card ≤ 1 + V.card * V.card * M ∧
      (∀ a ∈ C, Valid f a) ∧ ∀ S ⊆ V, ∃ a ∈ C, f.val S ≤ 8 * K * price a S := by
  have chooseAll : ∀ T : ℚ, ∃ C : Finset (Vec ι), C.card ≤ M ∧
      (∀ a ∈ C, Valid f a) ∧ (0 < T → ∀ S ⊆ V, Covers f K T C S) := by
    intro T
    by_cases hT : 0 < T
    · obtain ⟨C, hsize, hvalid, hcover⟩ := one T hT
      exact ⟨C, hsize, hvalid, fun _ => hcover⟩
    · exact ⟨∅, by simp, by simp, fun h => (hT h).elim⟩
  obtain ⟨C, hC⟩ := Classical.skolem.mp chooseAll
  let I := V ×ˢ Icc 1 V.card
  let scale := fun p : ι × ℕ => (p.2 : ℚ) * f.val {p.1} / (8 * K)
  let covers := fun p => C (scale p)
  let z : Vec ι := fun _ => 0
  refine ⟨insert z (I.biUnion covers), ?_, ?_, ?_⟩
  · have hsize : (I.biUnion covers).card ≤ V.card * V.card * M := by
      refine card_biUnion_le.trans ?_
      have hbound := sum_le_card_nsmul I (fun p => (covers p).card) M
        (fun p _ => (hC (scale p)).1)
      simpa [I, Nat.card_Icc, nsmul_eq_mul] using hbound
    exact (card_insert_le _ _).trans (by omega)
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · refine ⟨fun _ => le_rfl, fun S => ?_⟩
      simpa [price, z] using scales_nonneg f S
    · obtain ⟨p, _, hp⟩ := mem_biUnion.mp ha
      exact (hC (scale p)).2.1 a hp
  · intro S hSV
    by_cases hS : 0 < f.val S
    · obtain ⟨i, hi, j, hj, hlo, hhi⟩ := singleton_multiple f S hS
      have hp : (i, j) ∈ I := by
        obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
        exact mem_product.mpr ⟨hSV hi, mem_Icc.mpr ⟨hj₁, hj₂.trans (card_le_card hSV)⟩⟩
      have h8 : 0 < 8 * K := by linarith
      let T := scale (i, j)
      have hT : 0 < T := div_pos (hS.trans_le hlo) h8
      have heq : 8 * K * T = (j : ℚ) * f.val {i} := mul_div_cancel₀ _ h8.ne'
      have hsmall : 4 * K * T < f.val S := by linarith
      obtain ⟨a, ha, hprice⟩ :=
        ((hC T).2.2 hT S hSV).resolve_left (not_le.mpr hsmall)
      refine ⟨a, mem_insert_of_mem (mem_biUnion.mpr ⟨(i, j), hp, ha⟩), ?_⟩
      exact hlo.trans (heq.ge.trans (mul_le_mul_of_nonneg_left hprice.le h8.le))
    · refine ⟨z, mem_insert_self _ _, ?_⟩
      simpa [price, z] using (le_of_not_gt hS)

end
end Sketch
