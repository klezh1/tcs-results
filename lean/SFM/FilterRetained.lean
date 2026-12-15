module

public import SFM.FilterRegion
public import SFM.CrossingTransfer

/-!
# Reading the conditional crossing bound from the two registration lists

At a retained world each active matching edge and each inside edge was
charged on its own earlier retained event. Slot identifiers distinguish
repeated insertions of one pair. Outside edges are instead charged
against the ordinary birth certificate.
-/

@[expose] public section
namespace SFM.FilterEpoch
open Finset Movement Resample Information Ticks Budget InformationCost
open scoped Classical
noncomputable section

variable {Ω ι J K L T : Type*} [Fintype Ω] [Fintype ι] [Fintype L]
  [Fintype J] [Fintype K] {μ : Law Ω} {X : L → Ω → Bool}
  {lost : Ω → Prop} {s : Scale} {n C N : ℕ}
  {A : Cover μ X ι T lost} {u : ℝ}

def g (X : L → Ω → Bool) (p : Law Ω) (G : Ω → Prop) (i j : L) :=
  gap G (X i) (X j) p.p

omit [Fintype L] in
theorem g_symm (p : Law Ω) (G : Ω → Prop) (i j : L) : g X p G i j = g X p G j i := by
  rw [g, g, gap_eq, gap_eq]
  exact congrArg (prob p.p) (funext fun _ => propext (and_congr Iff.rfl ne_comm))

omit [Fintype L] in
theorem g_tri (p : Law Ω) (G : Ω → Prop) (i j k : L) :
    g X p G i k ≤ g X p G i j + g X p G j k := by
  simp only [g, gap_eq]
  apply Epoch.split_event
  intro x h
  by_cases e : X i x = X j x
  · exact .inr ⟨h.1, e ▸ h.2⟩
  · exact .inl ⟨h.1, e⟩

omit [Fintype Ω] [Fintype L] in
theorem slots_cross (S : Epoch.Selections Ω J T) (edge : J → L × L) (keep : J → Ω → Prop)
    (a : Ω) (D : List J) (hd : D.Nodup) (ha : ∀ j ∈ D, S.active j a ∧ keep j a) :
    (Crossing.crossing (fun i => X i a) (D.map edge) : ℝ) ≤
      ∑ j, flag (S.hit (fun k => joint X (edge k) (keep k)) j) a := by
  let f := fun j => flag (S.hit (fun k => joint X (edge k) (keep k)) j) a
  have hc : (Crossing.crossing (fun i => X i a) (D.map edge) : ℝ) = ∑ j ∈ D.toFinset, f j := by
    induction D with
    | nil => simp [Crossing.crossing, Crossing.edgeSum]
    | cons j D ih =>
      have h := ha j List.mem_cons_self
      have hn := List.nodup_cons.mp hd
      rw [List.toFinset_cons, sum_insert (by simpa using hn.1), ← ih hn.2
        (fun k hk => ha k (List.mem_cons_of_mem _ hk))]
      simp only [List.map_cons, Crossing.crossing, Crossing.edgeSum, Nat.cast_add]
      congr 1
      by_cases he : X (edge j).1 a = X (edge j).2 a <;>
        simp [f, flag, Epoch.Selections.hit, joint, split, he, h]
  exact hc.trans_le (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => by unfold f flag; split <;> simp))

/-- A snapshot lists the slots still useful to the crossing argument.
The full region also remembers every retired matching registration. -/
structure Snapshot (R : Region A J K u) (p : Law Ω) (G : Ω → Prop) where
  current : Finset L
  inside : List K
  outside : List J
  inner_unique : inside.Nodup
  outer_unique : outside.Nodup
  graph : Crossing.Covers current (fun i j => g X p G i j ≤ 5 * u) (inside.map R.inner)
  matching : Crossing.Maintained univ current (g X p G) u (outside.map R.outer)
  regular : ∀ i ∈ univ \ current, ∀ j ∈ univ \ current,
    born μ X (i,j) ≤ 2 * g X p G i j
  inner_old : ∀ x, 0 < p.p x → G x → ∀ k ∈ inside, R.insert.active k x ∧ R.keep k x
  outer_old : ∀ x, 0 < p.p x → G x → ∀ j ∈ outside, R.add.active j x ∧ R.entry j x

namespace Snapshot

variable {p : Law Ω} {G : Ω → Prop} {R : Region A J K u} (P : Snapshot R p G)

theorem charged (x : Ω) (hx : 0 < p.p x) (hg : G x) :
    (Crossing.crossing (fun i => X i x) (P.inside.map R.inner) : ℝ) +
    (Crossing.crossing (fun i => X i x) (P.outside.map R.outer) : ℝ) ≤ R.counter x := by
  rw [R.counter_eq, add_comm]
  exact add_le_add
    (slots_cross R.add R.outer R.entry x P.outside P.outer_unique (P.outer_old x hx hg))
    (slots_cross R.insert R.inner R.keep x P.inside P.inner_unique (P.inner_old x hx hg))

end Snapshot

/-- Birth distances are at most one. For large thresholds there is no
need for a dyadic level larger than the unit scale. -/
theorem birth_matching {z : Bool → L} (V : FilterBirth.Valid X z s n μ) (hn : 2 ≤ n)
    (x : Ω) (hx : 0 < μ.p x) {r : ℝ} (hr : 1 / (n : ℝ)^3 ≤ r)
    (M : List (L × L)) (hm : Crossing.Matching univ M)
    (hu : Crossing.Uses (fun i j => born μ X (i,j) ≤ r) M) :
    (Crossing.crossing (fun i => X i x) M : ℝ) ≤ FilterBirth.bound s * (2 * r) := by
  have h1 : 1 / (n : ℝ)^3 ≤ (1:ℝ) := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega)))
  obtain ⟨l,hl,hl'⟩ := round_up hn (le_min hr h1) (min_le_of_right_le (by norm_num))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (hl'.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))) (s.nn 32000003))
  apply V.matching l x hx M hm
  intro i j he
  exact (le_min (hu i j he) (prob_le_one μ.nonneg μ.total _)).trans hl

/-- The ordinary and retained-edge bills are bounded before taking the
rounding overhead of the requested radius. -/
theorem dyadic {p : Law Ω} {G : Ω → Prop} {z : Bool → L}
    (V : FilterBirth.Valid X z s n μ) (hn : 2 ≤ n) (l : Levels n)
    (R : Region A J K (unit l)) (P : Snapshot R p G)
    (x : Ω) (hx : 0 < μ.p x) (hp : 0 < p.p x) (hg : G x)
    (hc : ¬R.excessive s x) {k : ℕ}
    (ht : Centering.HasMatching (fun i j => g X p G i j ≤ unit l ∧ X i x ≠ X j x) univ k) :
    (k : ℝ) ≤ (4 * cutoff s + 80 * FilterBirth.bound s) * unit l := by
  let B := ⌊FilterBirth.bound s * (2 * (10 * unit l))⌋₊
  have hu := unit_pos l
  have hu' : 1 / (n : ℝ)^3 ≤ 10 * unit l := by
    have h := unit_ge hn l
    rw [← div_div, div_right_comm] at h
    linarith
  have hbirth (D) (hm : Crossing.Matching univ D)
      (hd : Crossing.Uses (fun i j => born μ X (i,j) ≤ 10 * unit l) D) :
      Crossing.crossing (fun i => X i x) D ≤ B :=
    Nat.le_floor (birth_matching V hn x hx hu' D hm hd)
  have he := Crossing.conditional_matching (fun i => X i x) hu.le
    (g_symm p G) (g_tri p G) P.matching P.graph
    (fun i j => born μ X (i,j)) P.regular hbirth ht
  have hc' := (P.charged x hp hg).trans (le_of_not_gt hc)
  have hb : (B : ℝ) ≤ FilterBirth.bound s * (2 * (10 * unit l)) :=
    Nat.floor_le (mul_nonneg (s.nn _) (by positivity))
  apply le_trans (Nat.cast_le.mpr he)
  push_cast
  linarith only [hb, hc', Nat.cast_nonneg (α := ℝ)
    (Crossing.crossing (fun i => X i x) (P.outside.map R.outer))]

end
end SFM.FilterEpoch
