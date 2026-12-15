module

public import SFM.FilterRegister
public import SFM.EpochCountsRemoved

/-!
# Actual events for the two subsequent exclusion rules

Identification erases exactly the retained disagreements of two current
classes. The matching filter counts one bit for each actual insertion
that crosses the true cut while its world is still retained.
-/

@[expose] public section
namespace SFM.FilterEpoch
open Finset Movement Resample Information Ticks Budget InformationCost
open scoped Classical
noncomputable section

variable {Ω ι J K L T : Type*} [Fintype Ω] [Fintype ι] [Fintype L]
  [Fintype J] [Fintype K] {μ : Law Ω} {X : L → Ω → Bool}
  {lost : Ω → Prop} (A : Cover μ X ι T lost) {s : Scale} {n C N : ℕ}

def joint (X : L → Ω → Bool) (e : L × L) (G : Ω → Prop) (x : Ω) :=
  G x ∧ split X e x

def floor (s : Scale) := s.p (-32000064)
def cutoff (s : Scale) := s.p 32000016

/-- All keys are public slots. The two matching snapshots may differ,
even for a retirement within a single public transcript. -/
structure Region (J K : Type*) [Fintype J] [Fintype K] (u : ℝ) where
  add : Epoch.Selections Ω J T
  retire : Epoch.Selections Ω J T
  outer : J → L × L
  entry : J → Ω → Prop
  exit : J → Ω → Prop
  nested : ∀ i a, retire.active i a → add.active i a ∧ (exit i a → entry i a)
  cheap : ∀ i a, 0 < μ.p a → add.active i a →
    gap (entry i) (X (outer i).1) (X (outer i).2) (kernel μ (add.view i) a) ≤ u
  costly : ∀ i a, 0 < μ.p a → retire.active i a →
    4 * u ≤ gap (exit i) (X (outer i).1) (X (outer i).2) (kernel μ (retire.view i) a)
  unpaid : ∀ a, 0 < μ.p a → Replacements (A.vertices a)
    (chosen add a \ chosen retire a) outer
  insert : Epoch.Selections Ω K T
  inner : K → L × L
  keep : K → Ω → Prop
  short : ∀ i a, 0 < μ.p a → insert.active i a →
    gap (keep i) (X (inner i).1) (X (inner i).2) (kernel μ (insert.view i) a) ≤ 5 * u
  history : ∀ a, 0 < μ.p a → Inserted (A.vertices a) (chosen insert a) inner

namespace Region
variable {A} {u : ℝ} (R : Region A J K u)

def first (i : J) := joint X (R.outer i) (R.entry i)
def last (i : J) := joint X (R.outer i) (R.exit i)
def inside (i : K) := joint X (R.inner i) (R.keep i)

def counter (a : Ω) :=
  ∑ i, flag ((combined R.add R.insert).hit (Sum.elim R.first R.inside) i) a

omit [Fintype L] in
theorem counter_eq (a : Ω) :
    R.counter a =
      (∑ j, flag (R.add.hit R.first j) a) + ∑ k, flag (R.insert.hit R.inside k) a := by
  rw [counter, Fintype.sum_sum_type]
  rfl

def excessive (s : Scale) (a : Ω) := cutoff s * u < R.counter a

def register (F : Bounds s L n C N) (hu : 0 < u) :
    Epoch.Register μ J (J ⊕ K) T A.size (s.p 1) (cutoff s) where
  add := R.add
  retire := R.retire
  early := R.first
  late := R.last
  graph := combined R.add R.insert
  bad := Sum.elim R.first R.inside
  u := u
  pos := hu
  nested i a h he :=
    ⟨(R.nested i a h).1, (R.nested i a h).2 he.1, he.2⟩
  cheap i a ha h := by
    have hh := R.cheap i a ha h
    rw [gap_eq] at hh
    exact hh
  expensive i a ha h := by
    have hh := R.costly i a ha h
    rw [gap_eq] at hh
    exact hh
  accounting a ha := additions_le R.add R.retire a _ _ (R.unpaid a ha)
  sparse a ha := by
    rw [combined_tally, add_comm, ← chosen_card R.insert]
    exact add_le_add (Inserted.bound F (R.history a ha)) le_rfl
  price i a ha h := by
    cases i with
    | inl j =>
      have hh := R.cheap j a ha h
      rw [gap_eq] at hh
      exact hh.trans (by linarith)
    | inr k =>
      have hh := R.short k a ha h
      rw [gap_eq] at hh
      exact hh
  stop := R.excessive s
  excess _ _ h := h.le

end Region

/-- Each identification drops a distinct birth label. A pair of
distinct birth labels declared equal must be covered at the end,
including a final update immediately before the cap is tested. -/
structure Merges (J : Type*) [Fintype J] (s : Scale) where
  slot : Epoch.Selections Ω J T
  edge : J → L × L
  keep : J → Ω → Prop
  threshold : ∀ i a, 0 < μ.p a → slot.active i a →
    let p := kernel μ (slot.view i) a
    let z := prob p (keep i)
    0 < z ∧ gap (keep i) (X (edge i).1) (X (edge i).2) p / z ≤ floor s
  distinct : ∀ i, (edge i).1 ≠ (edge i).2
  fresh : ∀ a, 0 < μ.p a → Set.InjOn (fun i => (edge i).1) (chosen slot a)
  label : Ω → L → L
  identified : ∀ a, 0 < μ.p a → ∀ i, slot.active i a →
    label a (edge i).1 = label a (edge i).2
  covered : ∀ a, 0 < μ.p a → ∀ i j, i ≠ j → label a i = label a j →
    i ∈ A.vertices a ∨ j ∈ A.vertices a

namespace Merges
variable {A} (M : Merges A J s)

def erased (i : J) := joint X (M.edge i) (M.keep i)

omit [Fintype L] in
theorem price (i : J) (a : Ω) (ha : 0 < μ.p a) (hi : M.slot.active i a) :
    prob (kernel μ (M.slot.view i) a) (M.erased i) ≤ floor s := by
  obtain ⟨hz, hm⟩ := M.threshold i a ha hi
  have h := (div_le_iff₀ hz).mp hm
  rw [gap_eq] at h
  exact h.trans (mul_le_of_le_one_right (s.nn _) (prob_le_one (kernel_nonneg _ _ _)
    (kernel_total _ _ ha) _))

omit [Fintype L] in
theorem count (a : Ω) (ha : 0 < μ.p a) :
    M.slot.tally a ≤ 2 * A.size a := by
  let S := (chosen M.slot a).image (fun i => (M.edge i).1)
  have hh : S.card = (chosen M.slot a).card := card_image_of_injOn (M.fresh a ha)
  have hnon (x) (hx : x ∈ S) : ∃ y, x ≠ y ∧ M.label a x = M.label a y := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact ⟨_, M.distinct i, M.identified a ha i (mem_filter.mp hi).2⟩
  let P : EpochCounts.ZeroClasses (A.vertices a) S := ⟨M.label a, hnon, M.covered a ha⟩
  rw [← chosen_card, ← hh, Cover.size]
  exact_mod_cast P.bound

end Merges

end
end SFM.FilterEpoch
