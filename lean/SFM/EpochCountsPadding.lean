module
public import SFM.Layers
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-!
# Deterministic padded partitions

Grow concentric balls on the active labels until a shell at most doubles
the count. Mark the inner ball as padded and remove the larger ball. The
owner map assigns labels in an intermediate ball to the current center.
One pass pads at least half the active labels.
-/

@[expose] public section

namespace SFM.Padding

open Finset Layers

variable {α : Type*} {D : α → α → ℝ} {L : ℕ} {r : ℝ}

/-- One shell with bounded growth, by doubling. -/
private theorem slow_shell (a : ℕ → ℕ) (ha : 0 < a 0) (hl : a L < 2 ^ L) :
    ∃ j < L, a (j + 1) ≤ 2 * a j := by
  by_contra! h
  have aux (j : ℕ) (hj : j ≤ L) : 2 ^ j ≤ a j := by
    induction j with
    | zero => rw [pow_zero]; omega
    | succ j ih =>
      rw [pow_succ, mul_comm]
      exact le_trans (Nat.mul_le_mul_left 2 (ih (by omega))) (h j (by omega)).le
  exact hl.not_ge (aux L le_rfl)

/-- One pass. Centers of nonsingleton cells must lie among the
active points. This keeps the recursive choices distinct. -/
private theorem pass (hD : IsPseudometric D) (hr : 0 < r) (W : Finset α) (hw : W.card < 2 ^ L) :
    ∃ (f : α → α) (E : Finset α), E ⊆ W ∧ W.card ≤ 2 * E.card ∧
      (∀ i, f i = i ∨ f i ∈ W) ∧
      (∀ i j, f i = f j → D i j ≤ 4 * L * r) ∧
      ∀ i ∈ E, ∀ j, D i j ≤ r → f i = f j := by
  classical
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · subst W
      refine ⟨id, ∅, Subset.rfl, by simp, fun i ↦ Or.inl rfl, ?_, by simp⟩
      intro i j hij
      change i = j at hij
      rw [hij, hD.self]
      positivity
    let B (k : ℕ) := W.filter fun i ↦ D x i ≤ 2 * k * r
    have sub (k : ℕ) : B k ⊆ W := filter_subset _ _
    have cen (k : ℕ) : x ∈ B k := mem_filter.mpr ⟨hx, by rw [hD.self]; positivity⟩
    obtain ⟨k, hk, hg⟩ := slow_shell (fun k ↦ (B k).card)
      (card_pos.mpr ⟨x, cen 0⟩) ((card_le_card (sub L)).trans_lt hw)
    let U := W \ B (k+1)
    have us : U ⊂ W := sdiff_ssubset (sub _) ⟨x, cen _⟩
    obtain ⟨f, E, hs, hc, hf, hd, hp⟩ := ih U us ((card_lt_card us).trans hw)
    have outside (i : α) (hi : i ∈ U) : 2 * (k : ℝ) * r + 2 * r < D x i := by
      obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
      have aux : 2 * ((k+1 : ℕ) : ℝ) * r < D x i :=
        lt_of_not_ge (fun h ↦ hn (mem_filter.mpr ⟨hi,h⟩))
      rw [Nat.cast_succ] at aux
      linarith only [aux]
    have inside (i : α) (hi : i ∈ B k) : D x i ≤ 2 * (k : ℝ) * r :=
      (mem_filter.mp hi).2
    let I (i : α) := D x i ≤ 2 * (k : ℝ) * r + r
    have near (i : α) (hi : i ∈ B k) (j : α) (hj : D i j ≤ r) : I j :=
      (hD.triangle x i j).trans (add_le_add (inside i hi) hj)
    have far (i : α) (hi : i ∈ U) (j : α) (hj : D i j ≤ r) : ¬ I j := by
      have hji := hD.triangle x j i
      rw [hD.symm j i] at hji
      unfold I
      linarith only [hji, hj, outside i hi]
    have self (i : α) : D i i ≤ r := (hD.self i).le.trans hr.le
    have distinct (i : α) (hi : ¬ I i) : f i ≠ x := by
      intro he
      rcases hf i with hi' | hi'
      · rw [hi'] at he
        subst i
        exact hi (near x (cen k) x (self x))
      · rw [he] at hi'
        exact (mem_sdiff.mp hi').2 (cen _)
    let g (i : α) := if I i then x else f i
    refine ⟨g, B k ∪ E, union_subset (sub k) (hs.trans us.1), ?_, ?_, ?_, ?_⟩
    · have hdj : Disjoint (B k) E := disjoint_left.mpr fun i hi he ↦
        far i (hs he) i (self i) (near i hi i (self i))
      rw [card_union_of_disjoint hdj]
      unfold U at hc
      rw [card_sdiff_of_subset (sub _)] at hc
      omega
    · intro i
      by_cases hi : I i
      · exact Or.inr (by simpa only [g, ite_eq_left hi] using hx)
      · rw [show g i = f i from ite_eq_right hi]
        exact (hf i).imp_right (fun h ↦ us.1 h)
    · intro i j hij
      unfold g at hij
      split at hij <;> split at hij
      · rename_i hi hj
        have hk' : (k : ℝ) + 1 ≤ L := by exact_mod_cast hk
        have hix := hD.triangle i x j
        rw [hD.symm i x] at hix
        unfold I at hi hj
        linarith only [hix, hi, hj, hr, mul_le_mul_of_nonneg_right hk' hr.le]
      · rename_i _ hj
        exact False.elim (distinct j hj hij.symm)
      · rename_i hi _
        exact False.elim (distinct i hi hij)
      · exact hd i j hij
    · intro i hi j hj
      rcases mem_union.mp hi with hi | hi
      · simp only [g, ite_eq_left (near i hi i (self i)), ite_eq_left (near i hi j hj)]
      · simpa only [g, ite_eq_right (far i (hs hi) i (self i)), ite_eq_right (far i (hs hi) j hj)]
          using hp i hi j hj

/-- Halve the number of unpadded points at each step. -/
private theorem passes (hD : IsPseudometric D) (hr : 0 < r)
    {m : ℕ} (hm : m ≤ L) (W : Finset α) (hw : W.card < 2 ^ m) :
    ∃ f : Fin m → α → α, (∀ k i j, f k i = f k j → D i j ≤ 4 * L * r) ∧
      ∀ i ∈ W, ∃ k, ∀ j, D i j ≤ r → f k i = f k j := by
  classical
  induction m generalizing W with
  | zero =>
    have he : W = ∅ := card_eq_zero.mp (by simpa using hw)
    exact ⟨Fin.elim0, fun k ↦ Fin.elim0 k, by simp [he]⟩
  | succ m ih =>
    obtain ⟨f,E,hs,hc,_,hd,hp⟩ := pass hD hr W
      (hw.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hm))
    have hw' : (W \ E).card < 2^m := by
      rw [card_sdiff_of_subset hs]
      rw [pow_succ] at hw
      omega
    obtain ⟨g,hd',hp'⟩ := ih (by omega) _ hw'
    refine ⟨Fin.cons f g, ?_, ?_⟩
    · intro k
      cases k using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hd
      | succ k => simpa only [Fin.cons_succ] using hd' k
    · intro i hi
      by_cases he : i ∈ E
      · exact ⟨0, by simpa only [Fin.cons_zero] using hp i he⟩
      · obtain ⟨k,hk⟩ := hp' i (mem_sdiff.mpr ⟨hi,he⟩)
        exact ⟨k.succ, by simpa only [Fin.cons_succ] using hk⟩

/-- At most one plus the ceiling binary logarithm many partitions suffice.
Each cell has diameter at most t/2. Every label has its entire closed
ball of radius t/(8L) in one of its cells. -/
theorem padded [Fintype α] (hD : IsPseudometric D) {t : ℝ} (ht : 0 < t) :
    let L := Nat.clog 2 (Fintype.card α) + 1
    ∃ f : Fin L → α → α, (∀ k i j, f k i = f k j → D i j ≤ t / 2) ∧
      ∀ i, ∃ k, ∀ j, D i j ≤ t / (8 * L) → f k i = f k j := by
  intro L
  have hw : (univ : Finset α).card < 2^L := by
    rw [card_univ]
    exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hl : 0 < (L : ℝ) := by unfold L; positivity
  have hr : 0 < t / (8 * L) := by positivity
  obtain ⟨f,hd,hp⟩ := passes hD hr le_rfl _ hw
  refine ⟨f, ?_, fun i ↦ hp i (mem_univ i)⟩
  intro k i j hij
  refine (hd k i j hij).trans_eq ?_
  rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
  ring

end SFM.Padding
