module

public import SFM.Core
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Addresses reused when positions or atom labels change

Positions are integer multiples of one mesh unit. Positions zero and
`top` encode pins. The old and new lattices use the same birth labels.
A label carries its own public data, including its atom identifier,
its tie priority and any slot keys used by a particular measurement.

A trace includes *both* endpoints. This handles a key change at a
fixed position and a move to or from a pin. A clean interval has the
same complete local data and, crucially, the same preceding **set**.
Thus every query in its local minor expands to the same original
address. This conclusion does not need submodularity or a promise
that conditional identifications hold on the actual input.
-/

@[expose] public section

namespace SFM.Repair

open Finset
open scoped Classical
noncomputable section

variable {α β K ι : Type*}

/-- The closed mesh segment from one position to another. -/
def segment (a b : ℕ) : Finset ℕ := Icc (min a b) (max a b)

def displacement (a b : ℕ) : ℕ := max a b - min a b

theorem segment_card (a b : ℕ) :
    (segment a b).card = displacement a b + 1 := by
  rw [segment, Nat.card_Icc, displacement]
  omega

theorem mem_segment {a b t : ℕ} :
    t ∈ segment a b ↔ min a b ≤ t ∧ t ≤ max a b := mem_Icc

theorem segment_self (a : ℕ) : segment a a = {a} := by
  simp [segment]

theorem not_mem_segment {a b t : ℕ} (h : t ∉ segment a b) : t ≤ a ↔ t ≤ b := by
  rw [mem_segment] at h
  omega

/-- The public geometry in birth coordinates. The type of the data
may contain several fields, priority ranks and atom identifiers. -/
structure Layout (α K : Type*) where
  pos : α → ℕ
  key : α → K

/-- Birth labels permitted to change. An overestimate is harmless. -/
def FixedOff (x y : Layout α K) (Z : Finset α) : Prop :=
  ∀ i ∉ Z, x.pos i = y.pos i ∧ x.key i = y.key i

def trace (x y : Layout α K) (Z : Finset α) : Finset ℕ :=
  Z.biUnion fun i => segment (x.pos i) (y.pos i)

theorem trace_card (x y : Layout α K) (Z : Finset α) :
    (trace x y Z).card ≤ ∑ i ∈ Z, (displacement (x.pos i) (y.pos i) + 1) := by
  unfold trace
  exact card_biUnion_le.trans_eq (sum_congr rfl fun i _ => segment_card _ _)

theorem trace_card_le {x y : Layout α K} {Z : Finset α} {D : ℕ}
    (hd : ∀ i ∈ Z, displacement (x.pos i) (y.pos i) ≤ D) :
    (trace x y Z).card ≤ Z.card * (D + 1) := by
  refine (trace_card x y Z).trans ?_
  simpa only [nsmul_eq_mul, Nat.cast_id] using
    sum_le_card_nsmul Z (fun i => displacement (x.pos i) (y.pos i) + 1) (D + 1)
      (fun i hi => Nat.add_le_add_right (hd i hi) 1)

/-- The entire physical query address is expanded from the birth
labels, regardless of later changes in their grouping. -/
def expand [DecidableEq β] (pre : Finset β) (atoms : α → Finset β)
    (S : Finset α) : Finset β := pre ∪ S.biUnion atoms

/-- A window of lattice positions, including any desired enlargement. -/
structure Band where
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi

def Band.sites (B : Band) := Icc B.lo B.hi

/-- The positions and keys of exterior elements are deliberately
forgotten. The prefix is needed for every minor query. -/
inductive Entry (K : Type*) where
  | before
  | inside (q : ℕ) (k : K)
  | after

def classify (top : ℕ) (B : Band) (q : ℕ) (k : K) : Entry K :=
  if top ≤ q ∨ B.hi < q then .before
  else if q = 0 ∨ q < B.lo then .after
  else .inside q k

def view (top : ℕ) (B : Band) (x : Layout α K) : α → Entry K :=
  fun i => classify top B (x.pos i) (x.key i)

theorem classify_above (top : ℕ) (B : Band) {q : ℕ} (k : K) (hq : B.hi < q) :
    classify top B q k = .before := by
  simp [classify, hq]

theorem classify_below (top : ℕ) (B : Band) {q : ℕ} (k : K) (hq : q < B.lo)
    (hl : B.lo ≤ top) : classify top B q k = .after := by
  have h₁ : ¬top ≤ q := by omega
  have h₂ : ¬B.hi < q := (hq.le.trans B.ordered).not_gt
  simp [classify, h₁, h₂, hq]

theorem classify_unaffected {top a b : ℕ} {B : Band} (ka kb : K) (ht : B.lo ≤ top)
    (h : Disjoint B.sites (segment a b)) :
    classify top B a ka = classify top B b kb := by
  have hdis : B.hi < min a b ∨ max a b < B.lo := by
    by_contra! hn
    have h₁ := B.ordered
    have hp : max B.lo (min a b) ∈ B.sites := mem_Icc.mpr (by omega)
    exact disjoint_left.mp h hp
      (mem_segment.mpr (by omega))
  rcases hdis with h | h
  · rw [classify_above _ _ _ (show B.hi < a by omega),
      classify_above _ _ _ (show B.hi < b by omega)]
  · rw [classify_below _ _ _ (show a < B.lo by omega) ht,
      classify_below _ _ _ (show b < B.lo by omega) ht]

/-- Equality of the public data needed to build a local ordering,
including the original prefix after changes of pins. -/
theorem view_eq {x y : Layout α K} {Z : Finset α} {B : Band} {top : ℕ}
    (h : FixedOff x y Z) (ht : B.lo ≤ top) (hd : Disjoint B.sites (trace x y Z)) :
    view top B x = view top B y := by
  funext i
  by_cases hi : i ∈ Z
  · exact classify_unaffected _ _ ht
      (hd.mono_right (fun _ hj => mem_biUnion.mpr ⟨i, hi, hj⟩))
  · simp only [view, (h i hi).1, (h i hi).2]

/-- The measurement record depends on the true prefix and the interior
positions and keys. It can be a whole adaptive program or a finite table. -/
theorem reuse {x y : Layout α K} {Z : Finset α} {B : Band} {top : ℕ}
    (h : FixedOff x y Z) (ht : B.lo ≤ top) (hd : Disjoint B.sites (trace x y Z))
    (record : (α → Entry K) → ι) :
    record (view top B x) = record (view top B y) :=
  congrArg record (view_eq h ht hd)

variable [Fintype α] [DecidableEq β]

def takeEntry (k : ℕ → K → Bool) : Entry K → Bool
  | .before => true
  | .inside q z => k q z
  | .after => false

def address (pre : Finset β) (atoms : α → Finset β) (v : α → Entry K)
    (u : α → ℕ → K → Bool) : Finset β :=
  expand pre atoms (univ.filter fun i => takeEntry (u i) (v i))

def preceding (pre : Finset β) (atoms : α → Finset β) (v : α → Entry K) : Finset β :=
  address pre atoms v (fun _ _ _ => false)

/-- A normalized local value with a possibly different global offset. -/
def minor (f : Finset β → ℝ) (offset : ℝ) (pre : Finset β) (atoms : α → Finset β)
    (v : α → Entry K) (u : α → ℕ → K → Bool) : ℝ :=
  (f (address pre atoms v u) - offset) - (f (preceding pre atoms v) - offset)

theorem address_eq {x y : Layout α K} {Z : Finset α} {B : Band} {top : ℕ}
    (h : FixedOff x y Z) (ht : B.lo ≤ top) (hd : Disjoint B.sites (trace x y Z))
    (pre : Finset β) (atoms : α → Finset β) :
    address pre atoms (view top B x) = address pre atoms (view top B y) :=
  reuse h ht hd (address pre atoms)

theorem minor_eq {x y : Layout α K} {Z : Finset α} {B : Band} {top : ℕ}
    (h : FixedOff x y Z) (ht : B.lo ≤ top) (hd : Disjoint B.sites (trace x y Z))
    (f : Finset β → ℝ) (u v : ℝ) (pre : Finset β) (atoms : α → Finset β) :
    minor f u pre atoms (view top B x) = minor f v pre atoms (view top B y) := by
  funext w
  rw [view_eq h ht hd, minor, minor]
  ring

end
end SFM.Repair
