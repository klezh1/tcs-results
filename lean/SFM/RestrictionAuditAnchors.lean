module

public import SFM.PressureAssembly
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Why the two-sided permutation test starts at the separation scale

The sampling law forces every live cell to come from opposite lists in
one window. The two anchors are themselves representatives of atoms in
these same lists. Thus the cross-list bound applies directly to their
distance. This argument does not lose either of the two tile diameters.
The last dyadic interval includes distance one.
-/

@[expose] public section
namespace SFM.RestrictionAudit

open Finset Interleave PermutationClock PressureAssembly SampleGrid
open scoped Classical
noncomputable section

variable {α ι κ γ β Ω Y : Type*} [Fintype κ]
  {L : Side α ι κ γ} {R : Side α ι κ β}

/-- Each tile has selected the representative of one of its own atoms. -/
def Anchored (L : Side α ι κ γ) (rep : ι → α) : Prop :=
  ∀ i j, ∃ a ∈ L.tilesOf i j, L.anchor (L.tilesOf i j) = rep a

theorem anchor_in_list {rep : ι → α} (h : Anchored L rep)
    {t : L.Draw} {k : κ} {i : ι} (hi : i ∈ L.atoms t k) :
    ∃ a ∈ L.atoms t k, L.point i = rep a := by
  obtain ⟨w, hw, hiw⟩ := List.mem_flatten.mp hi
  have hw' := hw
  unfold Side.order schedule at hw'
  obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hw'
  obtain ⟨j, he⟩ := List.mem_ofFn.mp hg
  subst w
  obtain ⟨a, ha, he⟩ := h g (t g j)
  exact ⟨a, List.mem_flatten.mpr ⟨_, hw, ha⟩, (L.consistent k t _ hw i hiw).trans he⟩

/-- The first inequality is required across the lists, including
atom pairs whose own cell would have zero weight. -/
def Opposite (L : Side α ι κ γ) (R : Side α ι κ β) (rep : ι → α)
    (d : α → α → ℝ) (s : ℝ) : Prop :=
  ∀ k t u, ∀ i ∈ L.atoms t k, ∀ j ∈ R.atoms u k, s ≤ d (rep i) (rep j)

variable [Fintype Ω] [Fintype Y] [DecidableEq α] [DecidableEq ι]
  [Fintype γ] [Fintype β] [DecidableEq γ] [DecidableEq β] {F : Tables Ω α ι κ}
  {N : ℕ} {G Λ : ℝ} (E : Probe F L R Y N G Λ)

/-- Even a transcript carrying extra observations cannot attribute a
live cell to a window whose lists do not contain it. -/
theorem live_opposite {y : Y} (hy : y ∈ E.law.live) :
    ∃ t u, (E.cellAt y).left ∈ L.atoms t (E.cellAt y).window ∧
      (E.cellAt y).right ∈ R.atoms u (E.cellAt y).window := by
  by_contra h
  let g : Cell α ι κ → ℝ := fun c => if c = E.cellAt y then 1 else 0
  have hz (t : L.Draw) (u : R.Draw) (o : Ω) : E.law.chance t u o y = 0 := by
    have he := E.recorded t u o g
    have hzero (k : κ) :
        Program.mean (F.f o) (readCell k F.atom (F.pre k) (L.atoms t k) (R.atoms u k) g)
          (sample F.atom (F.pre k) (L.atoms t k) (R.atoms u k)) = 0 := by
      rw [sample_law F.atom _ (F.submodular o) _ ((E.leftSettings u).disjoint k t)]
      split
      · refine div_eq_zero_iff.mpr (Or.inl (grid_eq_zero _ _ ?_))
        intro Q i hi j hj
        have hne (P : Finset α) : Cell.mk k P i j ≠ E.cellAt y := by
          intro heq
          apply h
          rw [← heq]
          exact ⟨t, u, hi, hj⟩
        simp only [testedCell, readCell, g, ite_eq_right (hne _), mul_zero]
      · rfl
    simp only [hzero, mul_zero, sum_const_zero] at he
    have hn (v : Y) (_ : v ∈ univ) : 0 ≤ E.law.chance t u o v * g (E.cellAt v) := by
      apply mul_nonneg (E.law.valid _ _ _ _)
      unfold g
      split <;> simp
    simpa [g] using (sum_eq_zero_iff_of_nonneg hn).mp he y (mem_univ y)
  have he : E.law.weight y = 0 := by simp [Channel.weight, Channel.joint, hz]
  exact (mem_filter.mp hy).2.ne' he

variable {s : ℝ} {rep : ι → α} {d : α → α → ℝ}

theorem anchor_separation (hl : Anchored L rep) (hr : Anchored R rep)
    (hc : Opposite L R rep d s) {y : Y} (hy : y ∈ E.law.live) :
    s ≤ E.distance d y := by
  obtain ⟨t, u, hi, hj⟩ := live_opposite E hy
  obtain ⟨a, ha, he⟩ := anchor_in_list hl hi
  obtain ⟨b, hb, he'⟩ := anchor_in_list hr hj
  rw [Probe.distance, he, he']
  exact hc _ t u a ha b hb

/-- Choose exactly the scales with starting point at most one. -/
theorem dyadic_end (hs : 0 < s) :
    ∃ n : ℕ, 1 < s * 2 ^ n ∧ ∀ j ∈ range n, s * 2 ^ j ≤ 1 := by
  have hex : ∃ n : ℕ, 1 < s * 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / s) (show (1 : ℝ) < 2 by norm_num)
    exact ⟨n, by rw [mul_comm]; exact (div_lt_iff₀ hs).mp hn⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hj =>
    le_of_not_gt (Nat.find_min hex (mem_range.mp hj))⟩

/-- The cover premise of `PressureAssembly.Probe.two_sided`, including
the upper endpoint of the range of disagreement probabilities. -/
theorem anchor_cover (hl : Anchored L rep) (hr : Anchored R rep)
    (hc : Opposite L R rep d s) (hu : ∀ a b, d a b ≤ 1) (hs : 0 < s) :
    ∃ n : ℕ, (∀ j ∈ range n, s * 2 ^ j ≤ 1) ∧
      ∀ y ∈ E.law.live, s ≤ E.distance d y ∧ E.distance d y < s * 2 ^ n := by
  obtain ⟨n, hn, hm⟩ := dyadic_end hs
  exact ⟨n, hm, fun _ hy => ⟨anchor_separation E hl hr hc hy, (hu _ _).trans_lt hn⟩⟩

end
end SFM.RestrictionAudit
