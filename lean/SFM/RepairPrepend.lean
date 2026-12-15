module

public import SFM.RepairJournal

/-!
# Charging the original addresses to measured samplers

Prepending the unpaid sublist preserves the entire implemented law.
Expanding each label to a disjoint atom over a fixed prefix preserves
submodularity, so this applies directly on a conditional minor.
-/

@[expose] public section
namespace SFM.Repair

open Finset MeasuredSample
open scoped Classical
noncomputable section

variable {α β : Type*} [DecidableEq β] {pre : Finset β} {atoms : α → Finset β}

def Apart (pre : Finset β) (atoms : α → Finset β) : Prop :=
  ∀ i j, i ≠ j → Disjoint (atoms i \ pre) (atoms j \ pre)

theorem expand_union [DecidableEq α] (pre : Finset β) (atoms : α → Finset β)
    (U V : Finset α) :
    expand pre atoms (U ∪ V) = expand pre atoms U ∪ expand pre atoms V := by
  rw [expand, union_biUnion, union_union_distrib_left]
  rfl

theorem expand_inter [DecidableEq α] (h : Apart pre atoms) (U V : Finset α) :
    expand pre atoms (U ∩ V) = expand pre atoms U ∩ expand pre atoms V := by
  ext x
  simp only [expand, mem_union, mem_inter, mem_biUnion]
  by_cases hx : x ∈ pre
  · simp [hx]
  simp only [hx, false_or]
  constructor
  · rintro ⟨i, ⟨hi,hj⟩,hm⟩
    exact ⟨⟨i, hi, hm⟩, ⟨i, hj, hm⟩⟩
  · rintro ⟨⟨i,hi,hm⟩,⟨j,hj,hn⟩⟩
    have hij : i = j := by
      by_contra he
      exact disjoint_left.mp (h i j he) (mem_sdiff.mpr ⟨hm,hx⟩) (mem_sdiff.mpr ⟨hn,hx⟩)
    subst j
    exact ⟨i,⟨hi,hj⟩,hm⟩

theorem expand_submodular [DecidableEq α] (h : Apart pre atoms) (f : Finset β → ℝ)
    (hf : IsSubmodular f) : IsSubmodular (f ∘ expand pre atoms) := by
  intro U V
  simp only [Function.comp_apply, expand_union, expand_inter h]
  exact hf _ _

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ]
    {h : History σ} {q d : ℕ} {D : Decoder σ τ} {v : Goal σ τ}

theorem compile_post (l : List (Finset σ)) (hv : Compiles (post l h) q D v) :
    Compiles h (q + l.length) D v := by
  induction l generalizing h with
  | nil => exact hv
  | cons a l ih => exact Compiles.ask a (ih hv)

theorem compile_batch (R : Finset (Finset σ)) (hp : (fresh h R).length ≤ d)
    (hv : Compiles (extend h R) q D v) : Compiles h (q + d) D v :=
  (compile_post (fresh h R) hv).mono (Nat.add_le_add_left hp q)

end

end
end SFM.Repair
