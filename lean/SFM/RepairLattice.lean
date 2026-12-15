module

public import SFM.RepairMesh

/-!
# Common lattice for all signed fields

The lattice can start at any offset and uses integer coordinates on
either side of zero. Its finite discretization contains the signed
breakpoints of every field. On the specified window every elementary
gap has exactly the prescribed mesh length.
-/

@[expose] public section
namespace SFM.Repair

open Finset Folds Widths
open scoped Classical
noncomputable section

variable {α ι : Type} {R : Finset ℝ} {o a b δ u : ℝ} {n d m : ℕ}

theorem mesh_gap (hm : Mesh R a δ n) {y : ℝ} (hy : y ∈ R)
    (ha : a < y) (hb : y ≤ tick a δ n) : levelGap R y = δ := by
  have hx : ∃ i < n, tick a δ (i+1) = y := by
    rw [← tick_zero a δ] at ha
    have h : ∃ j ≤ n, 0 < j ∧ tick a δ j = y := by
      rcases hb.eq_or_lt with e | h
      · exact ⟨n, le_rfl, (tick_increasing a hm.pos).lt_iff_lt.mp (ha.trans_eq e), e.symm⟩
      obtain ⟨j, hj, hj', he⟩ := hm.index le_rfl hy ha h
      exact ⟨j, hj'.le, hj, he⟩
    obtain ⟨j, hj, hj', he⟩ := h
    exact ⟨j-1, by omega, by rw [Nat.sub_add_cancel hj', he]⟩
  obtain ⟨i, hi, rfl⟩ := hx
  have he : R.filter (fun t => tick a δ i < t ∧ t ≤ tick a δ (i+1)) =
      {tick a δ (i+1)} := by
    ext t
    rw [mem_filter, mem_singleton]
    constructor
    · exact fun ⟨ht, hl, hr⟩ => hr.antisymm (hm.cells i hi _ ht hl)
    rintro rfl
    exact ⟨hy, tick_increasing a hm.pos (Nat.lt_succ_self i), le_rfl⟩
  have hh := sum_levelGap (hm.points _ hi.le) hy
    ((tick_increasing a hm.pos).monotone (Nat.le_succ i))
  rw [he, sum_singleton] at hh
  rw [hh, tick, tick]
  push_cast
  ring

theorem mesh_average (hm : Mesh R a δ n) (hδ : δ = u / m) :
    ∀ y ∈ R, a < y → y ≤ tick a δ n → levelGap R y = u / m :=
  fun _ hy hl hr => (mesh_gap hm hy hl hr).trans hδ

theorem mesh_covers (hm : Mesh R a δ n) (hd : 2 * n ≤ 2 ^ d) :
    ∀ y ∈ R, a < y → y ≤ tick a δ n →
      2 * (tick a δ n - a) ≤ 2 ^ d * levelGap R y := by
  intro y hy hl hr
  have h : 2 * (n : ℝ) ≤ 2 ^ d := by exact_mod_cast hd
  rw [mesh_gap hm hy hl hr, tick, add_sub_cancel_left, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hm.pos.le

/-- An integer lattice coordinate relative to an anchor. -/
def aligned (o δ x : ℝ) : Prop := ∃ k : ℤ, x = o + (k : ℝ) * δ

theorem aligned.plus {x y : ℝ} (hx : aligned o δ x) (hy : aligned 0 δ y) :
    aligned o δ (x + y) := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact ⟨i + j, by push_cast; ring⟩

theorem aligned.minus {x y : ℝ} (hx : aligned o δ x) (hy : aligned 0 δ y) :
    aligned o δ (x - y) := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact ⟨i - j, by push_cast; ring⟩

theorem aligned.tick {x : ℝ} (hδ : 0 < δ) (ha : aligned o δ a) (hx : aligned o δ x)
    (hl : a ≤ x) : ∃ j, Folds.tick a δ j = x := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hx
  have hij : i ≤ j := by
    exact_mod_cast (mul_le_mul_iff_left₀ hδ).mp (le_of_add_le_add_left hl)
  refine ⟨(j-i).toNat, ?_⟩
  rw [Folds.tick, ← Int.cast_natCast, Int.toNat_sub_of_le hij]
  push_cast
  ring

variable [Fintype α] [Fintype ι]

theorem common_mesh (q : α → ℝ) (z : ι → α → ℝ) (hδ : 0 < δ)
    (ha : aligned o δ a) (n : ℕ)
    (hq : ∀ j, aligned o δ (q j)) (hz : ∀ i j, aligned 0 δ (z i j)) :
    ∃ R, Mesh R a δ n ∧ (∀ i, Grid R q (z i)) ∧
      ∀ y ∈ R, a < y → y ≤ tick a δ n → levelGap R y = δ := by
  let P := (range (n+1)).image (tick a δ)
  let R := P ∪ univ.biUnion (fun i => changes q (z i))
  have points (i : ℕ) (hi : i ≤ n) : tick a δ i ∈ R :=
    mem_union_left _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hmem (i : ι) {x : ℝ} (hx : x ∈ changes q (z i)) : x ∈ R :=
    mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, hx⟩)
  have hm : Mesh R a δ n := by
    refine Mesh.of_points hδ points ?_
    intro x hx hl _
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact ⟨i, rfl⟩
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    apply aligned.tick hδ ha _ hl.le
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact (hq j).plus (hz i j)
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact (hq j).minus (hz i j)
  refine ⟨R, hm, ?_, fun _ hy hl hr => mesh_gap hm hy hl hr⟩
  intro i
  exact ⟨⟨_, points 0 (Nat.zero_le n)⟩, fun j =>
    hmem i (mem_union_left _ (mem_levels (q + z i) j)), fun j =>
    hmem i (mem_union_right _ (mem_levels (q - z i) j))⟩

end
end SFM.Repair
