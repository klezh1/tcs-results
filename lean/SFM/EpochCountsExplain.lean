module

public import SFM.EpochCountsRegisters

/-!
# The witnesses for a local mark

Marks are recorded on the birth coordinates. Each new one either
appears in a high-radius support, is an endpoint of a selected pair,
or belongs to a zero class of the current retained law.
-/

@[expose] public section
namespace SFM.Prior.Control.MemoryAt
open Finset Budget Movement Resample RestrictionAudit
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {g : Ground n} {s : Scale} {D : Grid s n}
    (A : MemoryAt s D ι g) (X : ι → SetAt n) (b : ℕ)

theorem explain (h : A.Good X b) {i : Index g.size} (hi : i ∈ A.marks X b) :
    i ≠ .inl false ∧ i ≠ .inl true ∧
      (i ∈ A.base.old ∨ (∃ k, s.p (-960000) < D.radius k ∧ i ∈ A.support X b k) ∨
       (∃ m, ∃ p ∈ (A.next X b h).sheet.pairs m, p.endpoint (g.origin i)) ∨
       ∃ j, i ≠ j ∧ A.gapAt X i j = 0) := by
  rw [A.marks_eq X b h] at hi
  let R := A.row X b h
  obtain ⟨hl,hh,hx⟩ := ((R.host A.base.sheet).mem A.base.old R.large).mp hi
  refine ⟨hl,hh,?_⟩
  rcases hx with hx|hx|hx|⟨j,hj,h₀⟩
  · exact Or.inl hx
  · let _ : DecidableEq (Index g.size) := fun i j => Classical.propDecidable (i = j)
    exact .inr (.inl (mem_filter.mp hx).2)
  · exact .inr (.inr (.inl hx))
  · refine .inr (.inr (.inr ⟨j,hj,?_⟩))
    change R.visit.g i j = 0
    change R.visit.raw i j = 0 at h₀
    rw [← R.visit.mul_gap,h₀,mul_zero]

theorem persists (h : A.Good X b) {i : Index g.size} (hi : i ∈ A.base.old)
    (hl : i ≠ .inl false) (hh : i ≠ .inl true) : i ∈ A.marks X b := by
  rw [A.marks_eq X b h]
  let R := A.row X b h
  exact ((R.host A.base.sheet).mem A.base.old R.large).mpr ⟨hl,hh,Or.inl hi⟩

theorem free_origin {i : Index g.size} (hl : i ≠ .inl false) (hh : i ≠ .inl true) :
    g.origin i ∈ EpochCounts.Ground.active g :=
  mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hl,hh⟩,rfl⟩

theorem free_mem (h : A.Good X b) {i : Index g.size} (hi : i ∈ A.marks X b) :
    g.origin i ∈ EpochCounts.Ground.active g :=
  free_origin (A.explain X b h hi).1 (A.explain X b h hi).2.1

end
end SFM.Prior.Control.MemoryAt
