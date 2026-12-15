module

public import SFM.RepairTieStage

/-!
# A bin viewed on the common birth carrier

This file concerns non-boundary bins. An arbitrary query in the live
bin expands to exactly the set obtained from its birth snapshot, with
the complete preceding set and one common choice per atom.
-/

@[expose] public section
namespace SFM.Repair

open Finset Phases Phases.Scores
open scoped Classical
noncomputable section

/-- A non-boundary bin together with the chosen local indexing of its
live atoms. This also records the maps to and from the birth carrier. -/
structure Chart (α Ω ι Z : Type) where
  birth : Scores α (Signs Z)
  active : Scores Ω (Signs Z)
  T : ℕ
  θ : ℝ
  b : ℕ
  o : α → Option Ω
  u : Ω ↪ α
  g : α → α
  e : ι ↪ Ω
  collapse : birth.Collapse active T o
  selected : ∀ i, o (u i) = some i
  rep : ∀ a i, o a = some i → g a = u i
  carrier : active.InBin θ e b
  nonneg : 0 ≤ θ
  small : θ ≤ 1
  low : birth.rawAt .bin θ 0 < b
  high : b < birth.rawAt .bin θ T
  balanced : birth.Balanced
  actual : active.Balanced

namespace Chart

variable {α Ω ι Z : Type} [Fintype α] [Fintype Ω] [Fintype ι] [Fintype Z]
  [DecidableEq α] [DecidableEq Ω] (c : Chart α Ω ι Z)

def wire := c.e.trans c.u
def name := c.b + c.birth.shift .bin c.θ
def residueKey := residue c.birth.K c.θ

def snapshot := c.birth.entry .bin c.name (c.birth.state c.residueKey)

omit [Fintype Ω] [Fintype ι] [DecidableEq α] [DecidableEq Ω] in
theorem inside_eq (a : α) :
    inside (c.snapshot a) ↔ c.birth.raw .bin c.θ a = c.b := by
  have he := location_eq c.balanced c.nonneg c.small .bin a
  change c.birth.place .bin (c.birth.state c.residueKey) (c.birth.pos a) =
    c.birth.raw .bin c.θ a + c.birth.shift .bin c.θ at he
  rw [snapshot, inside_entry, he, name, Nat.add_right_cancel_iff]

omit [Fintype Ω] [Fintype ι] [DecidableEq α] [DecidableEq Ω] in
theorem before_eq (a : α) :
    before (c.snapshot a) ↔ c.b < c.birth.raw .bin c.θ a := by
  have he := location_eq c.balanced c.nonneg c.small .bin a
  change c.birth.place .bin (c.birth.state c.residueKey) (c.birth.pos a) =
    c.birth.raw .bin c.θ a + c.birth.shift .bin c.θ at he
  rw [snapshot, before_entry, he, name, Nat.add_lt_add_iff_right]

omit [Fintype Ω] [Fintype ι] [DecidableEq α] [DecidableEq Ω] in
theorem wire_inside (i : ι) : inside (c.snapshot (c.wire i)) :=
  (c.inside_eq _).mpr ((c.collapse.raw_eq (c.selected (c.e i)) _ _).trans (c.carrier.mem i))

omit [Fintype Ω] [Fintype ι] [DecidableEq α] [DecidableEq Ω] in
theorem from_inside {a : α} (ha : inside (c.snapshot a)) :
    ∃ i, c.o a = some (c.e i) ∧ c.g a = c.wire i := by
  have he := (c.inside_eq _).mp ha
  cases ho : c.o a with
  | none =>
    rw [rawAt_eq] at he
    rcases c.collapse.pin a ho with hx|hx
    · rw [hx] at he
      exact (c.low.ne he).elim
    · rw [hx] at he
      exact (c.high.ne he.symm).elim
  | some j =>
    rw [c.collapse.raw_eq ho] at he
    obtain ⟨i, rfl⟩ := (c.carrier _).mpr he
    exact ⟨i, rfl, c.rep _ _ ho⟩

omit [Fintype ι] in
theorem address (S : Finset ι) :
    c.birth.lift c.T c.o (earlier (c.active.raw .bin c.θ) c.b ∪ S.map c.e) =
      Tie.selection c.g c.snapshot (S.map c.wire) := by
  ext a
  rw [mem_lift,Tie.selection,Tie.domain,precedingSet]
  simp only [mem_union,mem_filter,mem_univ,true_and,mem_map,inside_eq,before_eq,earlier]
  cases ho : c.o a with
  | none =>
    simp only [reduceCtorEq,and_false,exists_false,or_false]
    rw [rawAt_eq]
    have hl := c.low
    have hu := c.high
    have hT : (0:ℕ) ≠ c.T := fun he => by rw [he] at hl; omega
    rcases c.collapse.pin a ho with hx|hx <;> rw [hx] <;> omega
  | some j =>
    have hn : c.birth.pos a ≠ c.T := by
      rw [c.collapse.pos _ _ ho]
      exact (c.collapse.live j).2.ne
    simp only [hn,false_or,Option.some.injEq,c.collapse.raw_eq ho,c.rep _ _ ho]
    simp only [wire,Function.Embedding.trans_apply,c.u.injective.eq_iff]
    simp only [exists_eq_right']
    exact or_congr_right ⟨fun ⟨i,hi,hij⟩ => ⟨hij ▸ c.carrier.mem i, i,hi,hij⟩, And.right⟩

end Chart
end
end SFM.Repair
