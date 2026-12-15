module

public import SFM.FilterRetained

/-!
# Conditional crossings on arbitrary representative sets

A requested radius only has to be at least the smallest birth scale.
Larger radii are truncated at one and rounded up. The actual metric may
be the normalized retained probability, which dominates the joint mass.
-/

@[expose] public section
namespace SFM.FilterEpoch
open Finset Movement Resample Information Ticks Budget InformationCost Centering
open scoped Classical
noncomputable section

variable {β Ω ι J K L T : Type*} [Fintype Ω] [Fintype ι] [Fintype L]
  [Fintype J] [Fintype K] {μ : Law Ω} {X : L → Ω → Bool}
  {lost : Ω → Prop} {s : Scale} {n : ℕ}
  {A : Cover μ X ι T lost} {p : Law Ω} {G : Ω → Prop} {z : Bool → L}

omit [Fintype L] in
theorem transport [DecidableEq β] [DecidableEq L] {E : β → β → Prop} {Q : L → L → Prop}
    {V : Finset β} {k : ℕ} (e : β ↪ L) (he : ∀ i j, E i j → Q (e i) (e j))
    (hm : HasMatching E V k) (W : Finset L) (hw : ∀ i ∈ V, e i ∈ W) :
    HasMatching Q W k := by
  induction hm generalizing W with
  | empty => exact .empty _
  | @add V i j k hi hj hne he' _ ih =>
    refine .add (hw i hi) (hw j hj) (e.injective.ne hne) (he i j he') (ih _ ?_)
    intro a ha
    obtain ⟨hj', ha⟩ := mem_erase.mp ha
    obtain ⟨hi', ha⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨e.injective.ne hj', mem_erase.mpr ⟨e.injective.ne hi', hw a ha⟩⟩

theorem matching_rate (s : Scale) :
    (4 * cutoff s + 80 * FilterBirth.bound s) * 2 ≤ s.p 17 * s.n := by
  rw [cutoff, FilterBirth.bound, ← s.unit, s.mul]
  linarith only [s.step_le (show (32000003:ℤ) < 32000016 by decide),
    s.step_le (show (32000016:ℤ) < 17 + 32000000 by decide), s.nn 32000016]

/-- One ongoing visit, uniformly over the positive rows that are still
retained. There is no dependence on the matching presented for testing. -/
structure Certified (s : Scale) (R : ∀ l : Levels n, Region A J K (unit l))
    (p : Law Ω) (G : Ω → Prop) where
  snapshots : ∀ l, Snapshot (R l) p G
  support : ∀ x, 0 < p.p x → 0 < μ.p x
  safe : ∀ l x, 0 < p.p x → G x → ¬(R l).excessive s x

namespace Certified
variable {R : ∀ l : Levels n, Region A J K (unit l)} (D : Certified s R p G)

include D in
theorem crossings [DecidableEq β] (V : FilterBirth.Valid X z s n μ) (hn : 2 ≤ n)
    (e : β ↪ L) (d : β → β → ℝ) (hd : ∀ i j, g X p G (e i) (e j) ≤ d i j)
    (x : Ω) (hp : 0 < p.p x) (hg : G x) {r : ℝ} (hr : 1 / (n : ℝ)^3 ≤ r)
    {U : Finset β} {k : ℕ}
    (ht : HasMatching (fun i j => d i j ≤ r ∧ X (e i) x ≠ X (e j) x) U k) :
    (k : ℝ) ≤ s.p 17 * s.n * r := by
  have h1 : 1 / (n : ℝ)^3 ≤ (1:ℝ) := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega)))
  obtain ⟨l, hl, hl'⟩ := round_up hn (le_min hr h1) (min_le_of_right_le (by norm_num))
  have hm : HasMatching (fun i j => g X p G i j ≤ unit l ∧ X i x ≠ X j x) univ k := by
    refine transport e ?_ ht _ (fun _ _ => mem_univ _)
    intro i j h
    have hu : g X p G (e i) (e j) ≤ 1 := by
      rw [g, gap_eq]
      exact prob_le_one p.nonneg p.total _
    exact ⟨(le_min ((hd i j).trans h.1) hu).trans hl, h.2⟩
  have hu : unit l ≤ 2 * r :=
    hl'.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have hB : 0 ≤ FilterBirth.bound s := s.nn _
  have hc : 0 ≤ cutoff s := s.nn _
  apply (dyadic V hn l (R l) (D.snapshots l) x (D.support x hp) hp hg (D.safe l x hp hg) hm).trans
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4 * cutoff s + 80 * FilterBirth.bound s)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (matching_rate s) (le_trans (by positivity) hr)

include D in
theorem normalized [DecidableEq β] (V : FilterBirth.Valid X z s n μ) (hn : 2 ≤ n)
    (e : β ↪ L) (x : Ω) (hp : 0 < p.p x) (hg : G x)
    {r : ℝ} (hr : 1 / (n : ℝ)^3 ≤ r) {U : Finset β} {k : ℕ}
    (ht : HasMatching (fun i j => g X p G (e i) (e j) / prob p.p G ≤ r ∧
      X (e i) x ≠ X (e j) x) U k) :
    (k : ℝ) ≤ s.p 17 * s.n * r := by
  have hz : 0 < prob p.p G := by
    have h := single_le_sum (s := univ)
      (f := fun y => p.p y * flag G y)
      (fun i _ => mul_nonneg (p.nonneg i) (show 0 ≤ flag G i by unfold flag; split <;> simp))
      (mem_univ x)
    rw [flag, ite_eq_left hg, mul_one] at h
    exact hp.trans_le h
  refine D.crossings V hn e (fun i j => g X p G (e i) (e j) / prob p.p G) ?_ x hp hg hr ht
  intro i j
  rw [le_div_iff₀ hz]
  exact mul_le_of_le_one_right (gap_nonneg _ _ _ p.nonneg) (prob_le_one p.nonneg p.total _)

end Certified

end
end SFM.FilterEpoch
