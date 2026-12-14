module

public import Sketch.Basic

/-!
Repeating a one-pass price guarantee on the remaining family gives a
single collection of prices covering all subsets of the ground set.
-/

@[expose] public section
namespace Sketch
open Finset
open scoped Classical
noncomputable section

variable {ι : Type}

private theorem covers_enlarge {f : Fee ι} {K T : ℚ} {C D : Finset (Vec ι)}
    {S : Finset ι} (hCD : C ⊆ D) (h : Covers f K T C S) : Covers f K T D S := by
  rcases h with h | ⟨a, ha, hprice⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, hCD ha, hprice⟩

/-- A pass uses at most n prices, leaving at most a fraction b/a of the family. -/
private def Pass (f : Fee ι) (V : Finset ι) (p : Params) (n a b : ℕ) : Prop :=
  ∀ U : Family ι, U ⊆ V.powerset →
    ∃ (C : Finset (Vec ι)) (R : Family ι), R ⊆ U ∧ C.card ≤ n ∧
      (∀ x ∈ C, Valid f x) ∧ (∀ S ∈ U, S ∈ R ∨ Covers f p.K p.T C S) ∧
      a * R.card ≤ b * U.card

/-- Choose weights q so that q i times the remaining cardinality never increases. -/
private theorem Pass.iterate {f : Fee ι} {V : Finset ι} {p : Params} {n a b : ℕ}
    (step : Pass f V p n a b) (hb : 0 < b)
    (q : ℕ → ℕ) (hq : ∀ i, q (i + 1) * b ≤ q i * a) (k : ℕ) :
    Pass f V p (k * n) (q k) (q 0) := by
  induction k with
  | zero =>
    intro U _
    exact ⟨∅, U, Subset.rfl, by simp, by simp, fun _ hS => Or.inl hS, le_rfl⟩
  | succ k ih =>
    intro U hU
    obtain ⟨C, R, hR, hC, vC, cC, boundC⟩ := ih U hU
    obtain ⟨D, W, hW, hD, vD, cD, boundD⟩ := step R (hR.trans hU)
    refine ⟨C ∪ D, W, hW.trans hR, ?_, ?_, ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact (card_union_le C D).trans (Nat.add_le_add hC hD)
    · intro x hx
      exact (mem_union.mp hx).elim (vC x) (vD x)
    · intro S hS
      rcases cC S hS with hSR | hc
      · exact (cD S hSR).imp_right (covers_enlarge subset_union_right)
      · exact Or.inr (covers_enlarge subset_union_left hc)
    · apply Nat.le_of_mul_le_mul_left _ hb
      calc
        b * (q (k + 1) * W.card) = q (k + 1) * b * W.card := by ring
        _ ≤ q k * a * W.card := Nat.mul_le_mul_right _ (hq k)
        _ = q k * (a * W.card) := mul_assoc _ _ _
        _ ≤ q k * (b * R.card) := Nat.mul_le_mul_left _ boundD
        _ = b * (q k * R.card) := mul_left_comm _ _ _
        _ ≤ b * (q 0 * U.card) := Nat.mul_le_mul_left _ boundC

/-- At a fixed threshold, one-pass coverage of a fraction of every family
yields simultaneous coverage of every subset. -/
theorem threshold_repeat {ι : Type} (f : Fee ι) (V : Finset ι) (p : Params)
    (one : ∀ U : Family ι, U ⊆ V.powerset →
      ∃ C : Finset (Vec ι), C.card ≤ V.card ∧ (∀ a ∈ C, Valid f a) ∧
        (U.card : ℚ) ≤ 3 * (2 : ℚ)^p.J * (U.filter (Covers f p.K p.T C)).card) :
    ∃ C : Finset (Vec ι), C.card ≤ (V.card + 1) * (3 * 2^p.J) * V.card ∧
      (∀ a ∈ C, Valid f a) ∧ ∀ S ⊆ V, Covers f p.K p.T C S := by
  let d : ℕ := 3 * 2^p.J
  have hd : 0 < d := by unfold d; positivity
  -- The removed family has cardinality at least U.card / d.
  have single : Pass f V p V.card (d + 1) d := by
    intro U hU
    obtain ⟨C, hC, vC, bound⟩ := one U hU
    let P := Covers f p.K p.T C
    let R := U.filter fun S => ¬P S
    have hR : R ⊆ U := filter_subset _ _
    have count : U.card ≤ d * (U.filter P).card := by
      dsimp [d, P]
      exact_mod_cast bound
    have partition : (U.filter P).card + R.card = U.card :=
      card_filter_add_card_filter_not P
    refine ⟨C, R, hR, hC, vC, ?_, ?_⟩
    · intro S hS
      by_cases h : P S
      · exact Or.inr h
      · exact Or.inl (mem_filter.mpr ⟨hS, h⟩)
    · have hr := (card_le_card hR).trans count
      rw [add_mul, one_mul, ← partition, mul_add]
      omega
  -- After d passes the weight d + i has doubled.
  have half : Pass f V p (d * V.card) 2 1 := by
    have block := single.iterate hd (fun i => d + i) (by
      intro i
      nlinarith) d
    intro U hU
    obtain ⟨C, R, hR, hC, vC, cC, bound⟩ := block U hU
    refine ⟨C, R, hR, hC, vC, cC, ?_⟩
    rw [one_mul]
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [← mul_assoc, mul_two]
    simpa only [Nat.add_zero] using bound
  -- One more halving than the exponent of the initial cardinality suffices.
  have blocks := half.iterate (by decide) (fun i => 2^i)
    (by intro i; simp [pow_succ]) (V.card + 1)
  obtain ⟨C, R, _, hC, vC, cC, bound⟩ := blocks V.powerset Subset.rfl
  have empty : R = ∅ := by
    apply card_eq_zero.mp
    have hp : 0 < (2 : ℕ)^V.card := by positivity
    have h : 2^V.card * (2 * R.card) ≤ 2^V.card * 1 := by
      simpa only [pow_succ, pow_zero, one_mul, card_powerset, mul_assoc, mul_one] using bound
    have hr := Nat.le_of_mul_le_mul_left h hp
    omega
  refine ⟨C, ?_, vC, ?_⟩
  · rw [mul_assoc]
    exact hC
  · intro S hS
    exact (cC S (mem_powerset.mpr hS)).resolve_left (by simp [empty])

end
end Sketch
