module

public import SFM.RepairBinView
public import SFM.RepairBinTransfer
public import SFM.MeasuredSampleBinScore

/-!
# The data of an unchanged bin are exactly its stored data

The snapshot records the birth labels, their positions and the
origin-normalized slots. Every representative has the same data
as its live atom. The current key is therefore a common translation
of the stored totals, even when the lookup phase changes.
-/

@[expose] public section
namespace SFM.Repair.Chart

open Finset Phases Phases.Scores MeasuredSample
open scoped Classical
noncomputable section

variable {α Ω Ψ ι Z : Type} [Fintype α] [Fintype Ω] [Fintype Ψ] [Fintype ι]
    [DecidableEq α] [DecidableEq Ω] [DecidableEq Ψ] [Fintype Z]
    (c : Chart α Ω ι Z) (d : Chart α Ψ ι Z)

omit [Fintype Ω] [Fintype ι] [DecidableEq α] [DecidableEq Ω] in
theorem data (i : ι) :
    c.snapshot (c.wire i) = .inside (c.active.pos (c.e i))
      (c.birth.localKey (c.birth.state c.residueKey) (c.wire i)) := by
  have h := c.wire_inside i
  rw [snapshot, inside_entry] at h
  have hp : c.birth.pos (c.wire i) = c.active.pos (c.e i) :=
    c.collapse.pos _ _ (c.selected _)
  unfold snapshot entry
  dsimp only
  rw [h]
  simp [hp]

def shift := Fintype.card (Signs Z) * ⌊c.θ * c.birth.K⌋₊

omit [Fintype ι] in
theorem shifted (i : ι) :
    value (c.snapshot (c.wire i)) = c.active.restrictCount c.θ c.e i + c.shift := by
  rw [data]
  change total (c.birth.localKey (c.birth.state (residue c.birth.K c.θ)) (c.wire i)) = _
  rw [total_eq c.balanced c.nonneg c.small, wire, Function.Embedding.trans_apply,
    c.collapse.cnt c.balanced c.actual
    c.nonneg (c.selected (c.e i))]
  rfl

omit [Fintype Ω] [Fintype ι] [DecidableEq α] [DecidableEq Ω] in
theorem sites (i : ι) :
    (match c.snapshot (c.wire i) with
      | .inside q _ => q
      | _ => 0) = c.active.pos (c.e i) := by
  rw [data]

omit [Fintype Ω] [Fintype ι] [DecidableEq α] [DecidableEq Ω] in
theorem members :
    ∀ a, (∃ i, c.wire i = a) ↔ inside (c.snapshot a) ∧ c.g a = a := by
  intro a
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨c.wire_inside i, c.rep _ _ (c.selected _)⟩
  · rintro ⟨ha,hg⟩
    obtain ⟨i,_,hi⟩ := c.from_inside ha
    exact ⟨i, hi.symm.trans hg⟩

def localRank (c : Chart α Ω ι Z) (a : α) :=
  if inside (c.snapshot a) then c.g a else a

/-- Same local carrier, preceding set, interior slots, and classes. -/
structure Same (c : Chart α Ω ι Z) (d : Chart α Ψ ι Z) : Prop where
  snapshot : c.snapshot = d.snapshot
  wire : c.wire = d.wire
  interior : ∀ a, inside (c.snapshot a) → c.g a = d.g a

variable {c d}

omit [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq α] [DecidableEq Ω]
  [DecidableEq Ψ] in
theorem Same.positions (he : c.Same d) (i : ι) :
    c.active.pos (c.e i) = d.active.pos (d.e i) := by
  rw [← c.sites, ← d.sites, he.snapshot, he.wire]

omit [Fintype ι] in
theorem Same.keys (he : c.Same d) (i j : ι) :
    c.active.restrictCount c.θ c.e i < c.active.restrictCount c.θ c.e j ↔
      d.active.restrictCount d.θ d.e i < d.active.restrictCount d.θ d.e j := by
  rw [← Nat.add_lt_add_iff_right (k := c.shift), ← c.shifted, ← c.shifted,
    he.snapshot, he.wire, d.shifted, d.shifted, Nat.add_lt_add_iff_right]

omit [Fintype Ω] [Fintype Ψ] [Fintype ι] [DecidableEq Ω] [DecidableEq Ψ] in
theorem Same.selection (he : c.Same d) (U : Finset ι) :
    Tie.selection c.g c.snapshot (U.map c.wire) =
      Tie.selection d.g d.snapshot (U.map d.wire) := by
  rw [← he.snapshot, ← he.wire]
  unfold Tie.selection
  apply congrArg (precedingSet _ ∪ ·)
  apply filter_congr
  intro a ha
  rw [he.interior a (mem_filter.mp ha).2]

end
end SFM.Repair.Chart
