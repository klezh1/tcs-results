module

public import SFM.RepairReset
public import SFM.RepairLattice

/-!
# Passing from real localization to marked integer intervals

A displaced point and its old location are near the same marked
center. This includes a trace of length zero when keys alone differ.
The cover on the integer lattice takes actual extrema, avoiding any
rounding loss or assumption about where the marks lie relative to a
lattice origin.
-/

@[expose] public section
namespace SFM.Repair

open Finset Folds
open scoped Classical
noncomputable section

variable {α K η : Type*} {o δ r : ℝ} {D : ℕ}

theorem displacement_scaled (o : ℝ) (hδ : 0 < δ) (a b : ℕ) :
    (displacement a b : ℝ) * δ = |tick o δ a - tick o δ b| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr ((tick_increasing o hδ).monotone h)),
      displacement, max_eq_right h, min_eq_left h, Nat.cast_sub h, tick, tick]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr ((tick_increasing o hδ).monotone h)),
      displacement, max_eq_left h, min_eq_right h, Nat.cast_sub h, tick, tick]
    ring

theorem near_mark (hδ : 0 < δ) (hd : 2*r ≤ D * δ) {a b : ℕ} {p : ℝ}
    (ha : |tick o δ a - p| ≤ r) (hb : |tick o δ b - p| ≤ r) :
    displacement a b ≤ D := by
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (mul_le_mul_iff_left₀ hδ).mp
  rw [displacement_scaled o hδ]
  refine le_trans ?_ hd
  have h := abs_sub_le (tick o δ a) p (tick o δ b)
  rw [abs_sub_comm p (tick o δ b)] at h
  linarith only [h, ha, hb]

private def lo (U : Finset ℕ) : ℕ := if h : U.Nonempty then U.min' h else 0
private def hi (U : Finset ℕ) : ℕ := if h : U.Nonempty then U.max' h else 0

private theorem segment_extrema {U : Finset ℕ} {a b : ℕ} (ha : a ∈ U) (hb : b ∈ U) :
    segment a b ⊆ segment (lo U) (hi U) := by
  have hne : U.Nonempty := ⟨a, ha⟩
  rw [lo, hi, dite_eq_left hne, dite_eq_left hne]
  intro t ht
  have h₁ := U.min'_le a ha
  have h₂ := U.min'_le b hb
  have h₃ := U.le_max' a ha
  have h₄ := U.le_max' b hb
  rw [mem_segment] at ht ⊢
  omega

private theorem span_extrema (hδ : 0 < δ) (hd : 2*r ≤ D * δ)
    (U : Finset ℕ) (p : ℝ) (h : ∀ i ∈ U, |tick o δ i - p| ≤ r) :
    displacement (lo U) (hi U) ≤ D := by
  by_cases hu : U.Nonempty
  · rw [lo, hi, dite_eq_left hu, dite_eq_left hu]
    exact near_mark hδ hd (h _ (U.min'_mem hu)) (h _ (U.max'_mem hu))
  simp [lo, hi, hu, displacement]

variable {x y : Layout α K} {Z : Finset α} {C : Finset η} {u : Reset}

theorem motion_of_local (hf : FixedOff x y Z)
    (hz : Z.card ≤ u.moved) (hc : C.card ≤ u.marks)
    (hδ : 0 < δ) (hd : 2*r ≤ u.jump * δ)
    (p : η → ℝ) (hs : ∀ i ∈ Z, ∃ j ∈ C,
      |tick o δ (x.pos i) - p j| ≤ r ∧ |tick o δ (y.pos i) - p j| ≤ r) :
    ∃ a b, Program.Motion u x y Z C a b := by
  let U := fun j => ((Z.image x.pos) ∪ (Z.image y.pos)).filter
    (fun t => |tick o δ t - p j| ≤ r)
  refine ⟨fun j => lo (U j), fun j => hi (U j), hf, hz, hc, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨_, _, h₁, h₂⟩ := hs i hi
    exact near_mark hδ hd h₁ h₂
  · intro t ht
    obtain ⟨i, hi, ht⟩ := mem_biUnion.mp ht
    obtain ⟨j, hj, h₁, h₂⟩ := hs i hi
    have hx : x.pos i ∈ U j :=
      mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem x.pos hi), h₁⟩
    have hy : y.pos i ∈ U j :=
      mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem y.pos hi), h₂⟩
    exact mem_biUnion.mpr ⟨j, hj, segment_extrema hx hy ht⟩
  · intro j _
    exact span_extrema (o := o) hδ hd (U j) (p j) (fun _ hi => (mem_filter.mp hi).2)

/-- Positions alone can move even when all keys agree. A stationary
rekeying needs its own localization, but no displacement estimate. -/
theorem motion_of_keys (hq : α → ℝ) (hq' : α → ℝ)
    (hex : ∀ i, hq i = tick o δ (x.pos i)) (hey : ∀ i, hq' i = tick o δ (y.pos i))
    (hz : Z.card ≤ u.moved) (hc : C.card ≤ u.marks)
    (hδ : 0 < δ) (hd : 2*r ≤ u.jump * δ)
    (p : η → ℝ)
    (ho : ∀ i ∉ Z, hq i = hq' i ∧ x.key i = y.key i)
    (hm : ∀ i, hq i ≠ hq' i → ∃ j ∈ C, |hq i - p j| ≤ r ∧ |hq' i - p j| ≤ r)
    (hk : ∀ i ∈ Z, hq i = hq' i → ∃ j ∈ C, |hq i - p j| ≤ r) :
    ∃ a b, Program.Motion u x y Z C a b := by
  refine motion_of_local (o := o) ?_ hz hc hδ hd p ?_
  · intro i hi
    exact ⟨(tick_increasing o hδ).injective (by rw [← hex, ← hey, (ho i hi).1]),
      (ho i hi).2⟩
  · intro i hi
    simp only [← hex i, ← hey i]
    by_cases he : hq i = hq' i
    · obtain ⟨j, hj, h⟩ := hk i hi he
      exact ⟨j, hj, h, he ▸ h⟩
    exact hm i he

end
end SFM.Repair
