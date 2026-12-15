module

public import SFM.FilterCleanup
public import SFM.FilterBase

/-!
# Live consequences of the executable graph sweep

The current crossing matching is a sublist of the retained receipts.
The receipt check therefore supplies all costs in the path-transfer
argument directly, even without an epoch-wide list of slot witnesses.
-/

@[expose] public section
namespace SFM.FilterSweep
open Finset Movement Resample Information Budget InformationCost FilterEpoch Centering PressureAssembly
open scoped Classical
noncomputable section

variable {L Ω α O I W : Type*} [Fintype L] [Fintype Ω] [DecidableEq α]
  {n C N : ℕ} {s : Scale} {μ p : Law Ω} {z : Bool → L}
  {X : L → Ω → Bool} {V : Visit L Ω n}

omit [Fintype L] in
theorem sublist (c : L → Bool) {A B : List (L × L)} (h : A.Sublist B) :
    Crossing.crossing c A ≤ Crossing.crossing c B := by
  rw [← Crossing.filter_crossing_length, ← Crossing.filter_crossing_length]
  exact (h.filter _).length_le

namespace Ready
variable (D : Ready X s μ p V)
include D

theorem at_level (B : FilterBirth.Valid X z s n μ) (hn : 2 ≤ n)
    (l : Levels n) (x : Ω) (hx : 0 < μ.p x) (hg : V.keep x) {k : ℕ}
    (ht : HasMatching (fun i j => g X p V.keep i j ≤ unit l ∧ X i x ≠ X j x) univ k) :
    (k : ℝ) ≤ (4 * cutoff s + 80 * FilterBirth.bound s) * unit l := by
  let b := ⌊FilterBirth.bound s * (2 * (10 * unit l))⌋₊
  have hu := unit_pos l
  have hu' : 1 / (n : ℝ)^3 ≤ 10 * unit l := by
    have h := unit_ge hn l
    rw [← div_div, div_right_comm] at h
    linarith
  have birth (M) (hm : Crossing.Matching univ M)
      (hd : Crossing.Uses (fun i j => distance X μ i j ≤ 10 * unit l) M) :
      Crossing.crossing (fun i => X i x) M ≤ b :=
    Nat.le_floor (birth_matching B hn x hx hu' M hm hd)
  have he := Crossing.conditional_matching (fun i => X i x) hu.le (g_symm p V.keep)
    (g_tri p V.keep) (D.active l) (D.inside l) (distance X μ) D.regular birth ht
  have hc := D.accepted x hg l
  have hm : (Crossing.crossing (fun i => X i x) (V.store.data l).outer : ℝ) ≤
      Crossing.crossing (fun i => X i x) (V.store.receipts l) :=
    Nat.cast_le.mpr (sublist _ (V.store.included l))
  have hb : (b : ℝ) ≤ FilterBirth.bound s * (2 * (10 * unit l)) :=
    Nat.floor_le (mul_nonneg (s.nn _) (by positivity))
  apply le_trans (Nat.cast_le.mpr he)
  rw [bill, Crossing.crossing_append, Nat.cast_add] at hc
  push_cast
  linarith only [hb, hc, hm, Nat.cast_nonneg (α := ℝ)
    (Crossing.crossing (fun i => X i x) (V.store.data l).outer)]

theorem crossings (B : FilterBirth.Valid X z s n μ) (hn : 2 ≤ n)
    (e : α ↪ L) (d : α → α → ℝ)
    (hd : ∀ i j, g X p V.keep (e i) (e j) ≤ d i j)
    (x : Ω) (hx : 0 < μ.p x) (hg : V.keep x) {r : ℝ} (hr : 1 / (n : ℝ)^3 ≤ r)
    {U : Finset α} {k : ℕ} (ht : HasMatching
      (fun i j => d i j ≤ r ∧ X (e i) x ≠ X (e j) x) U k) :
    (k : ℝ) ≤ s.p 17 * s.n * r := by
  have h1 : 1 / (n : ℝ)^3 ≤ (1:ℝ) := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega)))
  obtain ⟨l, hl, hl'⟩ := round_up hn (le_min hr h1) (min_le_of_right_le (by norm_num))
  have hm : HasMatching (fun i j => g X p V.keep i j ≤ unit l ∧ X i x ≠ X j x) univ k := by
    refine transport e ?_ ht _ (fun _ _ => mem_univ _)
    intro i j h
    have hu : g X p V.keep (e i) (e j) ≤ 1 := by
      rw [g, gap_eq]
      exact prob_le_one p.nonneg p.total _
    exact ⟨(le_min ((hd i j).trans h.1) hu).trans hl, h.2⟩
  have hu : unit l ≤ 2 * r :=
    hl'.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have hB : 0 ≤ FilterBirth.bound s := s.nn _
  have hc : 0 ≤ cutoff s := s.nn _
  apply (D.at_level B hn l x hx hg hm).trans
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4 * cutoff s + 80 * FilterBirth.bound s)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (matching_rate s) (le_trans (by positivity) hr)

theorem base (F₀ : Bounds s L n C N) (B : FilterBirth.Valid X z s n μ)
    (F : Tables O α I W) (U : Finset α) (e : α ↪ L) (d : α → α → ℝ)
    (hd : ∀ i j, g X p V.keep (e i) (e j) ≤ d i j)
    (row : O → Ω) (hp : ∀ o, 0 < μ.p (row o)) (hg : ∀ o, V.keep (row o))
    (hx : ∀ o i, i ∈ F.X o ↔ X (e i) (row o) = true)
    {t : ℝ} (ht : s.p (-32000065) ≤ t) :
    BaseField.Crossings s F U d t (s.p 17) := by
  intro u hu o k hm
  have hr : 1 / (n : ℝ)^3 ≤ u := by
    rw [← F₀.actual]
    exact (small_radius s).trans (ht.trans hu)
  refine D.crossings B F₀.positive e d hd (row o) (hp o) (hg o) hr (U := U) ?_
  refine transport (Function.Embedding.refl α) ?_ hm U (fun _ h => h)
  intro i j h
  refine ⟨h.1, fun he => h.2 ?_⟩
  change X (e i) (row o) = X (e j) (row o) at he
  simp only [Posterior.bit, hx, he]

end Ready

end
end SFM.FilterSweep
