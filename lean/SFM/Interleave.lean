module

public import SFM.Core

/-!
# Four-corner masses, stable interleavings and local slack

The labels of an order are indices `ι`. Each index `i` stands for a finite set
`A i` of original elements. With singleton atoms this gives ordinary greedy
prices. Prefixes and oracle arguments always live on the original ground set.

A stable interleaving is specified by its resulting list and a Boolean marking
of the first side. Filtering recovers the two original orders. The proof first
computes the change of *any* sum of prefix-dependent terms, then specializes
this identity to prices and to selected parts of possibly split atoms.
-/

@[expose] public section

noncomputable section

namespace SFM.Interleave

open Finset

variable {α ι : Type*} [DecidableEq α] {f : Finset α → ℝ}
  {P U V W : Finset α}

/-! ## Four-corner differences -/

/-- Four oracle values at the corners of the rectangle based at `P`. -/
def mass (f : Finset α → ℝ) (P U V : Finset α) : ℝ :=
  f (P ∪ U) + f (P ∪ V) - f P - f (P ∪ U ∪ V)

theorem mass_comm (f : Finset α → ℝ) (P U V : Finset α) :
    mass f P U V = mass f P V U := by
  unfold mass
  rw [union_right_comm P U V, add_comm]

@[simp] theorem mass_empty_left (f : Finset α → ℝ) (P V : Finset α) :
    mass f P ∅ V = 0 := by
  simp only [mass, union_empty]
  ring

@[simp] theorem mass_empty_right (f : Finset α → ℝ) (P U : Finset α) :
    mass f P U ∅ = 0 := by
  rw [mass_comm, mass_empty_left]

theorem mass_nonneg (hf : IsSubmodular f) (P : Finset α) (h : Disjoint U V) :
    0 ≤ mass f P U V := by
  have hsub := hf (P ∪ U) (P ∪ V)
  rw [← union_inter_distrib_left, disjoint_iff_inter_eq_empty.mp h, union_empty,
    ← union_assoc, union_right_comm P U P, union_self] at hsub
  unfold mass
  linarith only [hsub]

/-- The prefix of the second term includes the first part of the split. -/
theorem mass_union_left (f : Finset α → ℝ) (P U W V : Finset α) :
    mass f P (U ∪ W) V = mass f P U V + mass f (P ∪ U) W V := by
  simp only [mass, ← union_assoc]
  ring

theorem mass_union_right (f : Finset α → ℝ) (P U V W : Finset α) :
    mass f P U (V ∪ W) = mass f P U V + mass f (P ∪ V) U W := by
  rw [mass_comm, mass_union_left, mass_comm f P V U, mass_comm f (P ∪ V) W U]

theorem mass_mono_left (hf : IsSubmodular f) (P : Finset α) (h : Disjoint U V)
    (hs : W ⊆ U) : mass f P W V ≤ mass f P U V := by
  have h' := mass_nonneg hf (P ∪ W) (h.mono_left (sdiff_subset (s := U) (t := W)))
  have he := mass_union_left f P W (U \ W) V
  rw [union_sdiff_of_subset hs] at he
  rw [he]
  exact le_add_of_nonneg_right h'

theorem mass_mono_right (hf : IsSubmodular f) (P : Finset α) (h : Disjoint U V)
    (hs : W ⊆ V) : mass f P U W ≤ mass f P U V := by
  rw [mass_comm f P U W, mass_comm f P U V]
  exact mass_mono_left hf P h.symm hs

/-! ## Prefix sums and the grid of two orders -/

variable (A : ι → Finset α)

/-- The set of original elements represented by a list. -/
def cover : List ι → Finset α
  | [] => ∅
  | i :: l => A i ∪ cover l

@[simp] theorem cover_append (u v : List ι) :
    cover A (u ++ v) = cover A u ∪ cover A v := by
  induction u with
  | nil => simp [cover]
  | cons i u ih => simp only [List.cons_append, cover, ih, union_assoc]

theorem atom_subset_cover {i : ι} {u : List ι} (hi : i ∈ u) : A i ⊆ cover A u := by
  induction u with
  | nil => simp at hi
  | cons j u ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact subset_union_left
    · exact (ih hi).trans subset_union_right

/-- Sum a term at each label, using the union of its strict prefix with `P`. -/
def scan (F : Finset α → ι → ℝ) (P : Finset α) : List ι → ℝ
  | [] => 0
  | i :: u => F P i + scan F (P ∪ A i) u

theorem scan_append (F : Finset α → ι → ℝ) (P : Finset α) (u v : List ι) :
    scan A F P (u ++ v) = scan A F P u + scan A F (P ∪ cover A u) v := by
  induction u generalizing P with
  | nil => simp [scan, cover]
  | cons i u ih => simp only [List.cons_append, scan, ih, cover, union_assoc, add_assoc]

theorem scan_congr {F G : Finset α → ι → ℝ} {u : List ι} (P : Finset α)
    (h : ∀ Q i, i ∈ u → F Q i = G Q i) :
    scan A F P u = scan A G P u := by
  induction u generalizing P with
  | nil => rfl
  | cons i u ih =>
    rw [scan, scan, h P i List.mem_cons_self, ih _ (fun Q j hj ↦ h Q j (List.mem_cons_of_mem _ hj))]

theorem scan_eq_zero {F : Finset α → ι → ℝ} {u : List ι} (P : Finset α)
    (h : ∀ Q i, i ∈ u → F Q i = 0) : scan A F P u = 0 := by
  induction u generalizing P with
  | nil => rfl
  | cons i u ih =>
    rw [scan, h P i List.mem_cons_self, zero_add, ih _ (fun Q j hj ↦ h Q j (List.mem_cons_of_mem _ hj))]

theorem scan_mono {F G : Finset α → ι → ℝ} {u : List ι} (P : Finset α)
    (h : ∀ Q i, i ∈ u → F Q i ≤ G Q i) :
    scan A F P u ≤ scan A G P u := by
  induction u generalizing P with
  | nil => exact le_rfl
  | cons i u ih =>
    exact add_le_add (h P i List.mem_cons_self) (ih _ (fun Q j hj ↦ h Q j (List.mem_cons_of_mem _ hj)))

/-- Sum an entry over all pairs. The inner scan begins at the strict prefix
of the outer label, so each entry sees exactly the two earlier side prefixes. -/
def grid (H : Finset α → ι → ι → ℝ) (P : Finset α) (u v : List ι) : ℝ :=
  scan A (fun Q i ↦ scan A (fun R j ↦ H R i j) Q v) P u

variable (H : Finset α → ι → ι → ℝ)

@[simp] theorem grid_nil_left (P : Finset α) (v : List ι) :
    grid A H P [] v = 0 := rfl

@[simp] theorem grid_nil_right (P : Finset α) (u : List ι) :
    grid A H P u [] = 0 :=
  scan_eq_zero A P (fun _ _ _ ↦ rfl)

theorem grid_cons_left (P : Finset α) (i : ι) (u v : List ι) :
    grid A H P (i :: u) v =
      scan A (fun Q j ↦ H Q i j) P v + grid A H (P ∪ A i) u v := rfl

theorem grid_cons_right (P : Finset α) (j : ι) (u v : List ι) :
    grid A H P u (j :: v) =
      scan A (fun Q i ↦ H Q i j) P u + grid A H (P ∪ A j) u v := by
  induction u generalizing P with
  | nil => simp [scan]
  | cons i u ih =>
    rw [grid_cons_left, scan, ih, scan, grid_cons_left, union_right_comm P (A i) (A j)]
    ring

theorem grid_transpose (P : Finset α) (u v : List ι) :
    grid A H P u v = grid A (fun Q j i ↦ H Q i j) P v u := by
  induction u generalizing P with
  | nil => simp
  | cons i u ih => rw [grid_cons_left, grid_cons_right, ih]

theorem grid_append_left (P : Finset α) (u w v : List ι) :
    grid A H P (u ++ w) v = grid A H P u v + grid A H (P ∪ cover A u) w v :=
  scan_append A _ P u w

theorem grid_append_right (P : Finset α) (u v w : List ι) :
    grid A H P u (v ++ w) = grid A H P u v + grid A H (P ∪ cover A v) u w := by
  rw [grid_transpose, grid_append_left, grid_transpose A H P u v,
    grid_transpose A H (P ∪ cover A v) u w]

theorem grid_congr {H K : Finset α → ι → ι → ℝ} {u v : List ι} (P : Finset α)
    (h : ∀ Q i, i ∈ u → ∀ j, j ∈ v → H Q i j = K Q i j) :
    grid A H P u v = grid A K P u v :=
  scan_congr A P fun _ i hi ↦ scan_congr A _ fun Q j hj ↦ h Q i hi j hj

theorem grid_eq_zero {H : Finset α → ι → ι → ℝ} {u v : List ι} (P : Finset α)
    (h : ∀ Q i, i ∈ u → ∀ j, j ∈ v → H Q i j = 0) : grid A H P u v = 0 :=
  scan_eq_zero A P fun _ i hi ↦ scan_eq_zero A _ fun Q j hj ↦ h Q i hi j hj

theorem grid_mono {H K : Finset α → ι → ι → ℝ} {u v : List ι} (P : Finset α)
    (h : ∀ Q i, i ∈ u → ∀ j, j ∈ v → H Q i j ≤ K Q i j) :
    grid A H P u v ≤ grid A K P u v :=
  scan_mono A P fun _ i hi ↦ scan_mono A _ fun Q j hj ↦ h Q i hi j hj

/-- A single cell, retaining both of its atoms. -/
def cell (f : Finset α → ℝ) (Q : Finset α) (i j : ι) : ℝ := mass f Q (A i) (A j)

theorem grid_mass (f : Finset α → ℝ) (P : Finset α) (u v : List ι) :
    grid A (cell A f) P u v = mass f P (cover A u) (cover A v) := by
  induction u generalizing P with
  | nil => simp [cover]
  | cons i u ih =>
    rw [grid_cons_left, ih, cover, mass_union_left]
    congr 1
    clear ih
    induction v generalizing P with
    | nil => simp [scan, cover]
    | cons j v ihv => rw [scan, ihv, cover, mass_union_right]; rfl

theorem cell_nonneg (hf : IsSubmodular f) {u v : List ι}
    (h : Disjoint (cover A u) (cover A v)) (P : Finset α) {i j : ι}
    (hi : i ∈ u) (hj : j ∈ v) : 0 ≤ cell A f P i j :=
  mass_nonneg hf P (h.mono (atom_subset_cover A hi) (atom_subset_cover A hj))

section Indexed

variable [DecidableEq ι]

/-- Retaining a consecutive set of rows advances the prefix by the skipped rows. -/
theorem grid_restrict_left (P : Finset α) {a u b : List ι} (v : List ι)
    (hu : (a ++ u ++ b).Nodup) :
    grid A (fun Q i j ↦ if i ∈ u then H Q i j else 0) P (a ++ u ++ b) v =
      grid A H (P ∪ cover A a) u v := by
  obtain ⟨hau, _, hab⟩ := List.nodup_append.mp hu
  have ha := (List.nodup_append.mp hau).2.2
  have h₁ : ∀ i ∈ a, i ∉ u := fun i hi hu ↦ ha i hi i hu rfl
  have h₂ : ∀ i ∈ b, i ∉ u := fun i hi hu ↦
    hab i (List.mem_append.mpr (.inr hu)) i hi rfl
  rw [grid_append_left, grid_append_left,
    grid_eq_zero A (u := a) P (fun _ i hi _ _ ↦ ite_eq_right (h₁ i hi)),
    grid_eq_zero A (u := b) _ (fun _ i hi _ _ ↦ ite_eq_right (h₂ i hi)), zero_add, add_zero]
  exact grid_congr A _ fun _ _ hi _ _ ↦ ite_eq_left hi

/-- Every contiguous subrectangle in the actual grid recovers a four-corner
difference. Both earlier pieces are present in its prefix, neither suffix is. -/
theorem subrectangle_mass (f : Finset α → ℝ) (P : Finset α)
    {a u b c v d : List ι} (hu : (a ++ u ++ b).Nodup) (hv : (c ++ v ++ d).Nodup) :
    grid A (fun Q i j ↦ if i ∈ u then if j ∈ v then cell A f Q i j else 0 else 0)
        P (a ++ u ++ b) (c ++ v ++ d) =
      mass f (P ∪ cover A a ∪ cover A c) (cover A u) (cover A v) := by
  rw [grid_restrict_left A (fun Q i j ↦ if j ∈ v then cell A f Q i j else 0) P _ hu,
    grid_transpose, grid_restrict_left A (fun Q j i ↦ cell A f Q i j) _ _ hv,
    grid_transpose, grid_mass]

end Indexed

/-! ## Arbitrary interleavings -/

variable (F : Finset α → ι → ℝ)

/-- Change when moving `j` across `i`, from the right to the left of `i`. -/
def exchange (Q : Finset α) (i j : ι) : ℝ :=
  F Q j + F (Q ∪ A j) i - (F Q i + F (Q ∪ A i) j)

/-- Moving a single label in front of a whole list collects its column of exchanges. -/
theorem move_front (P : Finset α) (j : ι) (u v : List ι) :
    scan A F P (j :: (u ++ v)) - scan A F P (u ++ j :: v) =
      scan A (fun Q i ↦ exchange A F Q i j) P u := by
  induction u generalizing P with
  | nil => simp [scan]
  | cons i u ih =>
    have h := ih (P ∪ A i)
    rw [scan, union_right_comm P (A i) (A j)] at h
    rw [List.cons_append, List.cons_append, scan, scan, scan, scan, ← h]
    unfold exchange
    ring

section Indexed

variable [DecidableEq ι]

/-- In the initial concatenation all rows precede all columns. Keep just the
cells with the column strictly earlier in the target order `l`. -/
def inversions (l : List ι) (Q : Finset α) (i j : ι) : ℝ :=
  if l.idxOf j < l.idxOf i then H Q i j else 0

theorem grid_inversions_cons (P : Finset α) {k : ι} {l u v : List ι}
    (hu : k ∉ u) (hv : k ∉ v) :
    grid A (inversions H (k :: l)) P u v = grid A (inversions H l) P u v := by
  refine grid_congr A P ?_
  intro Q i hi j hj
  have hki : k ≠ i := by rintro rfl; exact hu hi
  have hkj : k ≠ j := by rintro rfl; exact hv hj
  simp only [inversions, List.idxOf_cons_ne l hki, List.idxOf_cons_ne l hkj, Nat.succ_lt_succ_iff]

/-- Compute the change from concatenating the first and second sides to the
specified stable interleaving. No assumption on the table of prefix terms is needed. -/
theorem stable_change (P : Finset α) (s : ι → Bool) {l : List ι} (hl : l.Nodup) :
    scan A F P l - scan A F P (l.filter s ++ l.filter (fun i ↦ !s i)) =
      grid A (inversions (exchange A F) l) P (l.filter s) (l.filter (fun i ↦ !s i)) := by
  induction l generalizing P with
  | nil => simp [scan]
  | cons k l ih =>
    obtain ⟨hk, hl⟩ := List.nodup_cons.mp hl
    have hn (b : ι → Bool) : k ∉ l.filter b := fun h ↦ hk (List.mem_filter.mp h).1
    have hg := grid_inversions_cons A (exchange A F) (P ∪ A k) (l := l) (hn s)
      (hn (fun i ↦ !s i))
    cases he : s k with
    | true =>
      simp only [List.filter_cons, he, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      rw [grid_cons_left, hg, ← ih _ hl, scan, scan, add_sub_add_left_eq_sub]
      rw [scan_eq_zero A P (fun Q j _ ↦ by simp [inversions]), zero_add]
    | false =>
      simp only [List.filter_cons, he, ↓reduceIte, Bool.not_false, Bool.false_eq_true]
      rw [grid_cons_right, hg, ← ih _ hl]
      have hc : scan A (fun Q i ↦ inversions (exchange A F) (k :: l) Q i k) P (l.filter s) =
          scan A (fun Q i ↦ exchange A F Q i k) P (l.filter s) := by
        refine scan_congr A P ?_
        intro Q i hi
        have hki : k ≠ i := by rintro rfl; exact hn s hi
        simp [inversions, List.idxOf_cons_ne l hki]
      rw [hc, ← move_front A F P k _ (l.filter (fun i ↦ !s i)), scan, scan]
      ring

end Indexed

/-! ## Prices and stable promotion -/

/-- A greedy price multiplied by a test coordinate. -/
def price (f : Finset α → ℝ) (z : ι → ℝ) (P : Finset α) (i : ι) : ℝ :=
  (f (P ∪ A i) - f P) * z i

theorem exchange_price (f : Finset α → ℝ) (z : ι → ℝ) (P : Finset α) (i j : ι) :
    exchange A (price A f z) P i j = cell A f P i j * (z j - z i) := by
  unfold exchange price cell mass
  rw [union_right_comm P (A j) (A i)]
  ring

/-- The greedy price vector changes by the sum of `cᵢⱼ(eⱼ - eᵢ)` over exactly
the inverted cells. The equality holds against every test vector `z`, hence
also for each individual coordinate. It needs no submodularity or normalization. -/
theorem stable_price_change [DecidableEq ι] (f : Finset α → ℝ) (z : ι → ℝ)
    (P : Finset α) (s : ι → Bool) {l : List ι} (hl : l.Nodup) :
    scan A (price A f z) P l -
        scan A (price A f z) P (l.filter s ++ l.filter (fun i ↦ !s i)) =
      grid A (inversions (fun Q i j ↦ cell A f Q i j * (z j - z i)) l)
        P (l.filter s) (l.filter (fun i ↦ !s i)) := by
  rw [stable_change A _ P s hl]
  exact grid_congr A P fun _ _ _ _ _ ↦ by simp only [inversions, exchange_price]

theorem scan_price_one (f : Finset α → ℝ) {z : ι → ℝ} (P : Finset α)
    {u : List ι} (hu : ∀ i ∈ u, z i = 1) :
    scan A (price A f z) P u = f (P ∪ cover A u) - f P := by
  induction u generalizing P with
  | nil => simp [scan, cover]
  | cons i u ih =>
    rw [scan, ih _ (fun j hj ↦ hu j (List.mem_cons_of_mem _ hj)), price, hu i List.mem_cons_self,
      cover, ← union_assoc]
    ring

/-- The price sum on the first side after promoting it to the front. -/
theorem promoted_total (f : Finset α → ℝ) (P : Finset α) (s : ι → Bool) (l : List ι) :
    scan A (price A f (fun i ↦ if s i then 1 else 0)) P
        (l.filter s ++ l.filter (fun i ↦ !s i)) =
      f (P ∪ cover A (l.filter s)) - f P := by
  rw [scan_append, scan_price_one A f P (fun _ hi ↦ ite_eq_left (List.mem_filter.mp hi).2)]
  have h : ∀ Q i, i ∈ l.filter (fun i ↦ !s i) →
      price A f (fun i ↦ if s i then 1 else 0) Q i = 0 := by
    intro Q i hi
    have he : s i = false := (Bool.not_eq_true' _).mp (List.mem_filter.mp hi).2
    simp [price, he]
  rw [scan_eq_zero A _ h, add_zero]

theorem scan_neg (P : Finset α) (u : List ι) :
    scan A (fun Q i ↦ -F Q i) P u = -scan A F P u := by
  induction u generalizing P with
  | nil => simp [scan]
  | cons i u ih => rw [scan, ih, scan]; ring

theorem grid_neg (P : Finset α) (u v : List ι) :
    grid A (fun Q i j ↦ -H Q i j) P u v = -grid A H P u v := by
  unfold grid
  simp only [scan_neg]

theorem grid_inversions_bounds [DecidableEq ι] (hf : IsSubmodular f)
    (P : Finset α) (l : List ι) {u v : List ι} (h : Disjoint (cover A u) (cover A v)) :
    0 ≤ grid A (inversions (cell A f) l) P u v ∧
      grid A (inversions (cell A f) l) P u v ≤ mass f P (cover A u) (cover A v) := by
  constructor
  · have hz : grid A (fun _ _ _ ↦ 0) P u v = 0 := grid_eq_zero A P (fun _ _ _ _ _ ↦ rfl)
    rw [← hz]
    refine grid_mono A P ?_
    intro Q i hi j hj
    unfold inversions
    split
    · exact cell_nonneg A hf h Q hi hj
    · exact le_rfl
  · rw [← grid_mass]
    refine grid_mono A P ?_
    intro Q i hi j hj
    unfold inversions
    split
    · exact le_rfl
    · exact cell_nonneg A hf h Q hi hj

/-- Stable promotion of the marked side gains its entire deficit. For disjoint
sides the gain lies between zero and the symmetric width in the minor. -/
theorem promotion_gain [DecidableEq ι] (hf : IsSubmodular f) (P : Finset α)
    (s : ι → Bool) {l : List ι} (hl : l.Nodup)
    (h : Disjoint (cover A (l.filter s)) (cover A (l.filter (fun i ↦ !s i)))) :
    let u := l.filter s
    let v := l.filter (fun i ↦ !s i)
    let gain := f (P ∪ cover A u) - f P -
      scan A (price A f (fun i ↦ if s i then 1 else 0)) P l
    gain = grid A (inversions (cell A f) l) P u v ∧
      0 ≤ gain ∧ gain ≤ mass f P (cover A u) (cover A v) := by
  dsimp only
  have he := stable_price_change A f (fun i ↦ if s i then 1 else 0) P s hl
  rw [promoted_total] at he
  have hg : grid A (inversions (fun Q i j ↦ cell A f Q i j *
        ((if s j then 1 else 0) - (if s i then 1 else 0))) l)
        P (l.filter s) (l.filter (fun i ↦ !s i)) =
      -grid A (inversions (cell A f) l) P (l.filter s) (l.filter (fun i ↦ !s i)) := by
    rw [← grid_neg]
    refine grid_congr A P ?_
    intro Q i hi j hj
    have hi' : s i = true := (List.mem_filter.mp hi).2
    have hj' : s j = false := (Bool.not_eq_true' _).mp (List.mem_filter.mp hj).2
    simp only [inversions, hi', hj', Bool.false_eq_true, ↓reduceIte]
    split <;> ring
  rw [hg] at he
  have hgain := congrArg Neg.neg he
  rw [neg_sub, neg_neg] at hgain
  exact ⟨hgain, hgain.symm ▸ grid_inversions_bounds A hf P l h⟩

/-! ## One grid for many intervals -/

theorem cover_filter_union (s : ι → Bool) (l : List ι) :
    cover A (l.filter s) ∪ cover A (l.filter (fun i ↦ !s i)) = cover A l := by
  induction l with
  | nil => simp [cover]
  | cons i l ih =>
    cases he : s i with
    | false =>
      simp only [List.filter_cons, he, Bool.false_eq_true, Bool.not_false, ↓reduceIte, cover]
      rw [union_left_comm, ih]
    | true =>
      simp only [List.filter_cons, he, Bool.false_eq_true, Bool.not_true, ↓reduceIte, cover]
      rw [union_assoc, ih]

section Indexed

variable [DecidableEq ι]

/-- Keep only inverted pairs within a common interval, using the order in that
interval to test the inversion. Singleton intervals allow untouched labels. -/
def within : List (List ι) → Finset α → ι → ι → ℝ
  | [], _, _, _ => 0
  | w :: ws, Q, i, j =>
    if i ∈ w then
      if j ∈ w then inversions H w Q i j else 0
    else if j ∈ w then 0 else within ws Q i j

/-- Off-diagonal rectangles vanish. In the remaining tail the prefix contains
precisely the union of the two parts of the leading interval. -/
theorem grid_within_cons (P : Finset α) (s : ι → Bool) {w : List ι} {ws : List (List ι)}
    (hd : List.Disjoint w ws.flatten) :
    grid A (within H (w :: ws)) P ((w ++ ws.flatten).filter s)
        ((w ++ ws.flatten).filter (fun i ↦ !s i)) =
      grid A (inversions H w) P (w.filter s) (w.filter (fun i ↦ !s i)) +
        grid A (within H ws) (P ∪ cover A w) (ws.flatten.filter s)
          (ws.flatten.filter (fun i ↦ !s i)) := by
  rw [List.filter_append, List.filter_append, grid_append_left, grid_append_right,
    grid_append_right]
  have htail {b : ι → Bool} {i : ι} (hi : i ∈ ws.flatten.filter b) : i ∉ w :=
    fun hiw ↦ hd hiw (List.mem_of_mem_filter hi)
  have h₁ : grid A (within H (w :: ws)) (P ∪ cover A (w.filter (fun i ↦ !s i)))
      (w.filter s) (ws.flatten.filter (fun i ↦ !s i)) = 0 := by
    refine grid_eq_zero A _ ?_
    intro Q i hi j hj
    rw [within, ite_eq_left (List.mem_of_mem_filter hi), ite_eq_right (htail hj)]
  have h₂ : grid A (within H (w :: ws)) (P ∪ cover A (w.filter s))
      (ws.flatten.filter s) (w.filter (fun i ↦ !s i)) = 0 := by
    refine grid_eq_zero A _ ?_
    intro Q i hi j hj
    rw [within, ite_eq_right (htail hi), ite_eq_left (List.mem_of_mem_filter hj)]
  rw [h₁, h₂, add_zero, zero_add, union_assoc, cover_filter_union]
  congr 1
  · refine grid_congr A P ?_
    intro Q i hi j hj
    rw [within, ite_eq_left (List.mem_of_mem_filter hi), ite_eq_left (List.mem_of_mem_filter hj)]
  · refine grid_congr A _ ?_
    intro Q i hi j hj
    rw [within, ite_eq_right (htail hi), ite_eq_right (htail hj)]

/-- The change from simultaneous stable separations back to the original
order is the indicated restriction of a *single* grid of the whole cut. -/
theorem simultaneous_change (P : Finset α) (s : ι → Bool) {ws : List (List ι)}
    (hl : ws.flatten.Nodup) :
    scan A F P ws.flatten -
        scan A F P (ws.flatMap (fun w ↦ w.filter s ++ w.filter (fun i ↦ !s i))) =
      grid A (within (exchange A F) ws) P (ws.flatten.filter s)
        (ws.flatten.filter (fun i ↦ !s i)) := by
  induction ws generalizing P with
  | nil => simp [scan]
  | cons w ws ih =>
    rw [List.flatten_cons] at hl
    obtain ⟨hw, ht, hd⟩ := List.nodup_append.mp hl
    rw [List.flatten_cons, List.flatMap_cons, scan_append, scan_append, cover_append,
      cover_filter_union, grid_within_cons A _ P s (List.disjoint_iff_ne.mpr hd),
      ← ih _ ht, ← stable_change A F P s hw]
    ring

end Indexed

/-! ## Local slack of split atoms -/

/-- The marginal of the selected part of one atom, evaluated at its full prefix. -/
def selectedPrice (f : Finset α → ℝ) (X P : Finset α) (i : ι) : ℝ :=
  f (P ∪ (X ∩ A i)) - f P

/-- The bracket of the local slack before its activation and normalization factors. -/
def localSlack (f : Finset α → ℝ) (X P : Finset α) (u : List ι) : ℝ :=
  f (P ∪ (X ∩ cover A u)) - f P - scan A (selectedPrice A f X) P u

@[simp] theorem localSlack_nil (f : Finset α → ℝ) (X P : Finset α) :
    localSlack A f X P [] = 0 := by
  simp [localSlack, cover, scan]

@[simp] theorem localSlack_singleton (f : Finset α → ℝ) (X P : Finset α) (i : ι) :
    localSlack A f X P [i] = 0 := by
  simp [localSlack, cover, scan, selectedPrice]

/-- The gap between a joint slack and the two local slacks is itself a
four-corner difference. The earlier interval is added in full to the later prefix. -/
theorem localSlack_append (f : Finset α → ℝ) (X P : Finset α) (u v : List ι) :
    localSlack A f X P (u ++ v) =
      localSlack A f X P u + localSlack A f X (P ∪ cover A u) v +
        mass f (P ∪ (X ∩ cover A u)) (cover A u) (X ∩ cover A v) := by
  unfold localSlack mass
  rw [cover_append, scan_append, inter_union_distrib_left, ← union_assoc,
    union_assoc P (X ∩ cover A u) (cover A u), union_eq_right.mpr inter_subset_right]
  ring

theorem disjoint_cover {u v : List ι}
    (h : ∀ i ∈ u, ∀ j ∈ v, Disjoint (A i) (A j)) : Disjoint (cover A u) (cover A v) := by
  induction u with
  | nil => simp [cover]
  | cons i u ih =>
    rw [cover, disjoint_union_left]
    refine ⟨?_, ih (fun k hk ↦ h k (List.mem_cons_of_mem _ hk))⟩
    have hi := h i List.mem_cons_self
    clear ih h
    induction v with
    | nil => simp [cover]
    | cons j v ihv =>
      rw [cover, disjoint_union_right]
      exact ⟨hi j List.mem_cons_self, ihv (fun k hk ↦ hi k (List.mem_cons_of_mem _ hk))⟩

theorem localSlack_superadditive (hf : IsSubmodular f) (X P : Finset α)
    {u v : List ι} (h : Disjoint (cover A u) (cover A v)) :
    localSlack A f X P u + localSlack A f X (P ∪ cover A u) v ≤
      localSlack A f X P (u ++ v) := by
  rw [localSlack_append]
  exact le_add_of_nonneg_right (mass_nonneg hf _ (h.mono_right inter_subset_right))

theorem localSlack_nonneg (hf : IsSubmodular f) (X P : Finset α) {u : List ι}
    (h : u.Pairwise (fun i j ↦ Disjoint (A i) (A j))) :
    0 ≤ localSlack A f X P u := by
  induction u generalizing P with
  | nil => simp
  | cons i u ih =>
    obtain ⟨hi, hu⟩ := List.pairwise_cons.mp h
    have hd : Disjoint (cover A [i]) (cover A u) := by
      refine disjoint_cover A ?_
      intro k hk
      rw [List.mem_singleton.mp hk]
      exact hi
    have hsum := localSlack_superadditive A hf X P hd
    rw [List.singleton_append, localSlack_singleton, zero_add] at hsum
    exact le_trans (ih _ hu) hsum

/-- Sum of the local brackets for successive windows with all their true prefixes. -/
def windowSlacks (f : Finset α → ℝ) (X P : Finset α) (ws : List (List ι)) : ℝ :=
  scan (cover A) (fun Q w ↦ localSlack A f X Q w) P ws

theorem windowSlacks_le (hf : IsSubmodular f) (X P : Finset α) {ws : List (List ι)}
    (h : ws.flatten.Pairwise (fun i j ↦ Disjoint (A i) (A j))) :
    windowSlacks A f X P ws ≤ localSlack A f X P ws.flatten := by
  unfold windowSlacks
  induction ws generalizing P with
  | nil => simp [scan]
  | cons w ws ih =>
    rw [List.flatten_cons] at h
    obtain ⟨_, ht, hd⟩ := List.pairwise_append.mp h
    rw [List.flatten_cons, scan]
    exact le_trans (add_le_add le_rfl (ih _ ht))
      (localSlack_superadditive A hf X P (disjoint_cover A hd))

/-- Numerator of the signed jump when `i` crosses from before `j` to after it. -/
def jumpNum (f : Finset α → ℝ) (X Q : Finset α) (i j : ι) : ℝ :=
  mass f Q (X ∩ A i) (A j) - mass f Q (A i) (X ∩ A j)

/-- Normalized signed jump. Real division returns zero at a zero cell. -/
def jump (f : Finset α → ℝ) (X Q : Finset α) (i j : ι) : ℝ :=
  jumpNum A f X Q i j / cell A f Q i j

theorem exchange_selectedPrice (f : Finset α → ℝ) (X Q : Finset α) (i j : ι) :
    exchange A (selectedPrice A f X) Q i j = -jumpNum A f X Q i j := by
  unfold exchange selectedPrice jumpNum mass
  rw [union_right_comm Q (A j) (X ∩ A i)]
  ring

theorem jump_swap (f : Finset α → ℝ) (X Q : Finset α) (i j : ι) :
    jump A f X Q j i = -jump A f X Q i j := by
  unfold jump jumpNum cell
  rw [mass_comm f Q (A j) (A i), mass_comm f Q (X ∩ A j) (A i),
    mass_comm f Q (A j) (X ∩ A i), ← neg_div, neg_sub]

theorem abs_jumpNum_le (hf : IsSubmodular f) (X Q : Finset α) {i j : ι}
    (hd : Disjoint (A i) (A j)) :
    |jumpNum A f X Q i j| ≤ cell A f Q i j := by
  unfold jumpNum cell
  rw [abs_sub_le_iff]
  exact ⟨le_trans (sub_le_self _ (mass_nonneg hf _ (hd.mono_right inter_subset_right)))
            (mass_mono_left hf _ hd inter_subset_right),
    le_trans (sub_le_self _ (mass_nonneg hf _ (hd.mono_left inter_subset_right)))
      (mass_mono_right hf _ hd inter_subset_right)⟩

theorem abs_jump_le_one (hf : IsSubmodular f) (X Q : Finset α) {i j : ι}
    (hd : Disjoint (A i) (A j)) : |jump A f X Q i j| ≤ 1 := by
  have hc : 0 ≤ cell A f Q i j := mass_nonneg hf _ hd
  rcases hc.eq_or_lt with h | h
  · simp [jump, ← h]
  rw [jump, abs_div, abs_of_pos h, div_le_iff₀ h, one_mul]
  exact abs_jumpNum_le A hf X Q hd

/-- Exact reconstruction also covers zero cells, whose numerator must vanish. -/
theorem cell_mul_jump (hf : IsSubmodular f) (X Q : Finset α) {i j : ι}
    (hd : Disjoint (A i) (A j)) :
    cell A f Q i j * jump A f X Q i j = jumpNum A f X Q i j := by
  unfold jump
  by_cases hc : cell A f Q i j = 0
  · have hn := abs_jumpNum_le A hf X Q hd
    rw [hc] at hn
    rw [hc, zero_mul, abs_eq_zero.mp (le_antisymm hn (abs_nonneg _))]
  exact mul_div_cancel₀ _ hc

/-- On a positive cell with unanimous atoms the jump is exactly the difference
of their two bits. -/
theorem jump_unanimous {Q : Finset α} (X : Finset α) {i j : ι} (b c : Bool)
    (hi : X ∩ A i = if b then A i else ∅) (hj : X ∩ A j = if c then A j else ∅)
    (hc : 0 < cell A f Q i j) :
    jump A f X Q i j = (if b then 1 else 0) - (if c then 1 else 0) := by
  have hn : mass f Q (A i) (A j) ≠ 0 := ne_of_gt hc
  unfold jump jumpNum cell
  rw [hi, hj]
  cases b <;> cases c <;> simp [hn]

theorem localSlack_stable_change [DecidableEq ι] (f : Finset α → ℝ) (X P : Finset α)
    (s : ι → Bool) {l : List ι} (hl : l.Nodup) :
    localSlack A f X P l -
        localSlack A f X P (l.filter s ++ l.filter (fun i ↦ !s i)) =
      grid A (inversions (jumpNum A f X) l) P (l.filter s) (l.filter (fun i ↦ !s i)) := by
  unfold localSlack
  rw [cover_append, cover_filter_union, sub_sub_sub_cancel_left]
  rw [← neg_sub, stable_change A _ P s hl, ← grid_neg]
  refine grid_congr A _ ?_
  intro Q i _ j _
  simp only [inversions, exchange_selectedPrice]
  split <;> simp

/-- In the mixed-atom experiment, every inverted cell contributes exactly
its mass times its normalized jump. This includes cells of zero mass. -/
theorem localSlack_weighted_change [DecidableEq ι] (hf : IsSubmodular f) (X P : Finset α)
    (s : ι → Bool) {l : List ι} (hl : l.Nodup)
    (hd : Disjoint (cover A (l.filter s)) (cover A (l.filter (fun i ↦ !s i)))) :
    localSlack A f X P l -
        localSlack A f X P (l.filter s ++ l.filter (fun i ↦ !s i)) =
      grid A (inversions (fun Q i j ↦ cell A f Q i j * jump A f X Q i j) l)
        P (l.filter s) (l.filter (fun i ↦ !s i)) := by
  rw [localSlack_stable_change A f X P s hl]
  refine grid_congr A P ?_
  intro Q i hi j hj
  have hij := hd.mono (atom_subset_cover A hi) (atom_subset_cover A hj)
  simp only [inversions, cell_mul_jump A hf X Q hij]

/-- Compare any two orders of a single block while preserving the surrounding
lists. The suffix cancels because the block's union is unchanged. -/
theorem localSlack_block_change (f : Finset α → ℝ) (X P : Finset α) (a b : List ι)
    {u v : List ι} (h : cover A u = cover A v) :
    localSlack A f X P (a ++ u ++ b) - localSlack A f X P (a ++ v ++ b) =
      localSlack A f X (P ∪ cover A a) u - localSlack A f X (P ∪ cover A a) v := by
  simp only [localSlack, scan_append, cover_append, h]
  ring

/-- The actual adjacent change for an arbitrary surrounding prefix and suffix. -/
theorem localSlack_adjacent (hf : IsSubmodular f) (X P : Finset α) (a b : List ι)
    {i j : ι} (hd : Disjoint (A i) (A j)) :
    localSlack A f X P (a ++ [j, i] ++ b) - localSlack A f X P (a ++ [i, j] ++ b) =
      cell A f (P ∪ cover A a) i j * jump A f X (P ∪ cover A a) i j := by
  have h : cover A [j, i] = cover A [i, j] := by simp [cover, union_comm]
  rw [localSlack_block_change A f X P a b h, cell_mul_jump A hf X _ hd]
  have he := exchange_selectedPrice A f X (P ∪ cover A a) i j
  unfold localSlack
  rw [h]
  simp only [scan, add_zero]
  unfold exchange at he
  linarith only [he]

/-! ## Sweeping a list across successive tiles -/

/-- Moving the entire second list to the front traverses every cell once.
The identity also applies to positions with repeated labels. -/
theorem swap_blocks (P : Finset α) (u v : List ι) :
    scan A F P (v ++ u) - scan A F P (u ++ v) = grid A (exchange A F) P u v := by
  induction v generalizing P with
  | nil => simp
  | cons j v ih =>
    rw [grid_cons_right, ← move_front A F P j u v, ← ih, List.cons_append, scan, scan]
    ring

theorem localSlack_swap (f : Finset α → ℝ) (X P : Finset α) (u v : List ι) :
    localSlack A f X P (v ++ u) - localSlack A f X P (u ++ v) =
      grid A (jumpNum A f X) P u v := by
  unfold localSlack
  rw [cover_append, cover_append, union_comm (cover A v), sub_sub_sub_cancel_left,
    ← neg_sub, swap_blocks, ← grid_neg]
  exact grid_congr A P fun _ _ _ _ _ ↦ by rw [exchange_selectedPrice, neg_neg]

theorem abs_localSlack_swap_le (hf : IsSubmodular f) (X P : Finset α)
    {u v : List ι} (h : Disjoint (cover A u) (cover A v)) :
    |localSlack A f X P (v ++ u) - localSlack A f X P (u ++ v)| ≤
      mass f P (cover A u) (cover A v) := by
  rw [localSlack_swap, ← grid_mass, abs_le, neg_le]
  constructor
  · rw [← grid_neg]
    refine grid_mono A P ?_
    intro Q i hi j hj
    have hd := h.mono (atom_subset_cover A hi) (atom_subset_cover A hj)
    exact le_trans (neg_le_abs _) (abs_jumpNum_le A hf X Q hd)
  · refine grid_mono A P ?_
    intro Q i hi j hj
    have hd := h.mono (atom_subset_cover A hi) (atom_subset_cover A hj)
    exact le_trans (le_abs_self _) (abs_jumpNum_le A hf X Q hd)

/-- Sum the absolute changes as the opposite list `v` crosses each successive
tile. The entire order is retained at every evaluation. -/
def variation (f : Finset α → ℝ) (X P : Finset α) (v a : List ι) : List (List ι) → ℝ
  | [] => 0
  | w :: ws =>
    |localSlack A f X P (a ++ (v ++ w) ++ ws.flatten) -
      localSlack A f X P (a ++ (w ++ v) ++ ws.flatten)| +
        variation f X P v (a ++ w) ws

/-- Total variation is bounded by the original rectangle mass, independently of
how many tiles move and whether the hidden set splits their atoms. -/
theorem variation_le (hf : IsSubmodular f) (X P : Finset α) (a : List ι)
    {v : List ι} {ws : List (List ι)} (h : Disjoint (cover A ws.flatten) (cover A v)) :
    variation A f X P v a ws ≤ mass f (P ∪ cover A a) (cover A ws.flatten) (cover A v) := by
  induction ws generalizing a with
  | nil => simp [variation, cover]
  | cons w ws ih =>
    rw [List.flatten_cons, cover_append, disjoint_union_left] at h
    have he : cover A (v ++ w) = cover A (w ++ v) := by rw [cover_append, cover_append, union_comm]
    rw [variation, localSlack_block_change A f X P a _ he, List.flatten_cons,
      cover_append, mass_union_left, union_assoc]
    have ht := ih (a ++ w) h.2
    rw [cover_append] at ht
    exact add_le_add (abs_localSlack_swap_le A hf X _ h.1) ht

end SFM.Interleave

end
