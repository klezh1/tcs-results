module

public import SFM.Core
import Mathlib.Data.Finset.Max

/-!
# A monotone sign base

The internal order is given by an injective rank into any linear order.
The vector is defined by extremal values, so ties between attaining sets
do not affect it. The two parts of the vector have disjoint supports,
separated by every minimizer. We also prove the interpolation property
of nested optimal sets used by the prefix sweep.
-/

@[expose] public section
namespace SFM.SignBase
open Finset

noncomputable section

variable {α β : Type*} [LinearOrder β]
variable (r : α ↪ β) {h h' : Finset α → ℝ} {A B : Finset α}

section Greedy
variable [DecidableEq α]

/-- Marginal price in the order induced on `S` by the rank `r`. -/
def greedyOn (h : Finset α → ℝ) (S : Finset α) (i : α) : ℝ :=
  let T := S.filter fun j => r j < r i
  h (insert i T) - h T

theorem sum_greedyOn (h : Finset α → ℝ) (S : Finset α) :
    ∑ i ∈ S, greedyOn r h S i = h S - h ∅ := by
  induction S using induction_on_max_value r with
  | empty => simp
  | insert i S hi hmax ih =>
    have hlast : (S.filter fun j => r j < r i) = S := by
      apply filter_eq_self.mpr
      intro j hj
      exact lt_of_le_of_ne (hmax j hj) fun he => hi (r.injective he ▸ hj)
    have hrest : ∑ j ∈ S, greedyOn r h (insert i S) j = ∑ j ∈ S, greedyOn r h S j := by
      refine sum_congr rfl fun j hj => ?_
      simp only [greedyOn, filter_insert, ite_eq_right (not_lt.mpr (hmax j hj))]
    rw [sum_insert hi, hrest, ih]
    simp only [greedyOn, filter_insert, lt_self_iff_false, ite_false, hlast]
    ring

theorem greedyOn_antitone (hh : IsSubmodular h) (hAB : A ⊆ B) (i : α) :
    greedyOn r h B i ≤ greedyOn r h A i := by
  let p := fun j => r j < r i
  have ht : A.filter p ⊆ B.filter p := filter_subset_filter _ hAB
  have hi : i ∉ B.filter p := fun hm => lt_irrefl _ (mem_filter.mp hm).2
  have hsub := hh (insert i (A.filter p)) (B.filter p)
  rw [insert_union, union_eq_right.mpr ht, insert_inter_of_notMem hi,
    inter_eq_left.mpr ht] at hsub
  exact sub_le_sub_iff.mpr hsub

variable [Fintype α]

theorem isBase_greedyOn (hh : IsSubmodular h) (h0 : h ∅ = 0) :
    IsBase h (greedyOn r h univ) := by
  constructor
  · intro S
    calc
      _ ≤ ∑ i ∈ S, greedyOn r h S i :=
        sum_le_sum fun i _ => greedyOn_antitone r hh (subset_univ S) i
      _ = h S := by rw [sum_greedyOn, h0, sub_zero]
  · rw [sum_greedyOn, h0, sub_zero]

end Greedy

/-- Minimum value on the subsets of `S`. -/
def lower (h : Finset α → ℝ) (S : Finset α) : ℝ :=
  S.powerset.inf' (powerset_nonempty _) h

theorem lower_le (h : Finset α → ℝ) (hAB : A ⊆ B) : lower h B ≤ h A :=
  inf'_le h (mem_powerset.mpr hAB)

theorem exists_lower (h : Finset α → ℝ) (S : Finset α) :
    ∃ T, T ⊆ S ∧ lower h S = h T := by
  obtain ⟨T, ht, he⟩ := exists_mem_eq_inf' (powerset_nonempty S) h
  exact ⟨T, mem_powerset.mp ht, he⟩

theorem lower_antitone (h : Finset α → ℝ) : Antitone (lower h) := by
  intro A B hAB
  obtain ⟨T, ht, he⟩ := exists_lower h A
  exact (lower_le h (ht.trans hAB)).trans he.ge

@[simp] theorem lower_empty (h : Finset α → ℝ) : lower h ∅ = h ∅ := by
  obtain ⟨T, ht, he⟩ := exists_lower h ∅
  rwa [subset_empty.mp ht] at he

variable [Fintype α]

/-- Minimum value on the whole Boolean lattice. -/
def minValue (h : Finset α → ℝ) : ℝ := lower h univ

@[simp] theorem lower_univ (h : Finset α → ℝ) : lower h univ = minValue h := rfl

theorem minValue_le (h : Finset α → ℝ) (S : Finset α) : minValue h ≤ h S :=
  inf'_le h (mem_powerset.mpr (subset_univ S))

theorem exists_minValue (h : Finset α → ℝ) : ∃ X, minValue h = h X := by
  obtain ⟨X, _, he⟩ := exists_mem_eq_inf' (powerset_nonempty univ) h
  exact ⟨X, he⟩

theorem exists_minimizer (h : Finset α → ℝ) : ∃ X, IsMinimizer h X := by
  obtain ⟨X, he⟩ := exists_minValue h
  exact ⟨X, fun S => he.ge.trans (minValue_le h S)⟩

theorem minValue_eq (hX : IsMinimizer h A) : minValue h = h A := by
  obtain ⟨X, he⟩ := exists_minValue h
  exact le_antisymm (minValue_le h A) ((hX X).trans he.ge)

variable [DecidableEq α]

/-- Minimum value on the supersets of `S`. -/
def upper (h : Finset α → ℝ) (S : Finset α) : ℝ :=
  minValue fun T => h (S ∪ T)

theorem upper_le (h : Finset α → ℝ) (hAB : A ⊆ B) : upper h A ≤ h B := by
  simpa [upper, union_eq_right.mpr hAB] using minValue_le (fun T => h (A ∪ T)) B

theorem exists_upper (h : Finset α → ℝ) (S : Finset α) :
    ∃ T, S ⊆ T ∧ upper h S = h T := by
  obtain ⟨T, he⟩ := exists_minValue fun T => h (S ∪ T)
  exact ⟨S ∪ T, subset_union_left, he⟩

theorem upper_monotone (h : Finset α → ℝ) : Monotone (upper h) := by
  intro A B hAB
  obtain ⟨T, ht, he⟩ := exists_upper h B
  exact (upper_le h (hAB.trans ht)).trans he.ge

@[simp] theorem upper_univ (h : Finset α → ℝ) : upper h univ = h univ := by
  obtain ⟨T, ht, he⟩ := exists_upper h univ
  rwa [univ_subset_iff.mp ht] at he

@[simp] theorem upper_empty (h : Finset α → ℝ) : upper h ∅ = minValue h := by
  simp [upper]

omit [Fintype α] in
/-- The mixed exchange inequality needs submodularity only for the first table. -/
theorem exchange (hh : IsSubmodular h) (hd : Monotone (fun S => h' S - h S))
    (X Y : Finset α) : h (X ∪ Y) + h' (X ∩ Y) ≤ h X + h' Y := by
  have hdiff : h' (X ∩ Y) - h (X ∩ Y) ≤ h' Y - h Y := hd inter_subset_right
  linarith only [hh X Y, hdiff]

omit [Fintype α] in
theorem lower_exchange (hh : IsSubmodular h) (hd : Monotone (fun S => h' S - h S))
    (A B : Finset α) :
    lower h (A ∪ B) + lower h' (A ∩ B) ≤ lower h A + lower h' B := by
  obtain ⟨X, hX, heX⟩ := exists_lower h A
  obtain ⟨Y, hY, heY⟩ := exists_lower h' B
  rw [heX, heY]
  exact (add_le_add (lower_le h (union_subset_union hX hY))
    (lower_le h' (inter_subset_inter hX hY))).trans (exchange hh hd X Y)

theorem upper_exchange (hh : IsSubmodular h) (hd : Monotone (fun S => h' S - h S))
    (A B : Finset α) :
    upper h (A ∪ B) + upper h' (A ∩ B) ≤ upper h A + upper h' B := by
  obtain ⟨X, hX, heX⟩ := exists_upper h A
  obtain ⟨Y, hY, heY⟩ := exists_upper h' B
  rw [heX, heY]
  exact (add_le_add (upper_le h (union_subset_union hX hY))
    (upper_le h' (inter_subset_inter hX hY))).trans (exchange hh hd X Y)

omit [Fintype α] in
theorem lower_submodular (hh : IsSubmodular h) : IsSubmodular (lower h) :=
  lower_exchange hh (h' := h) (by intro A B _; simp)

theorem upper_submodular (hh : IsSubmodular h) : IsSubmodular (upper h) :=
  upper_exchange hh (h' := h) (by intro A B _; simp)

/-- The function `K_h` in the sign-base construction. -/
def envelope (h : Finset α → ℝ) (S : Finset α) : ℝ :=
  upper h S + lower h S - minValue h

@[simp] theorem envelope_empty (h : Finset α → ℝ) : envelope h ∅ = h ∅ := by
  simp [envelope]

@[simp] theorem envelope_univ (h : Finset α → ℝ) : envelope h univ = h univ := by
  simp [envelope]

theorem envelope_le (hh : IsSubmodular h) (S : Finset α) : envelope h S ≤ h S := by
  obtain ⟨X, he⟩ := exists_minValue h
  have hu : upper h S ≤ h (S ∪ X) := upper_le h subset_union_left
  have hl : lower h S ≤ h (S ∩ X) := lower_le h inter_subset_left
  rw [envelope, he]
  exact sub_le_iff_le_add.mpr ((add_le_add hu hl).trans (hh S X))

theorem envelope_exchange (hh : IsSubmodular h) (hd : Monotone (fun S => h' S - h S))
    (A B : Finset α) :
    envelope h (A ∪ B) + envelope h' (A ∩ B) ≤ envelope h A + envelope h' B := by
  unfold envelope
  linarith only [upper_exchange hh hd A B, lower_exchange hh hd A B]

theorem envelope_submodular (hh : IsSubmodular h) : IsSubmodular (envelope h) :=
  envelope_exchange hh (h' := h) (by intro A B _; simp)

theorem envelope_difference (hh : IsSubmodular h) (hd : Monotone (fun S => h' S - h S)) :
    Monotone (fun S => envelope h' S - envelope h S) := by
  intro A B hAB
  have he := envelope_exchange hh hd A B
  rw [union_eq_right.mpr hAB, inter_eq_left.mpr hAB] at he
  linarith only [he]

/-- The specified sign base for a fixed internal order. -/
def canonical (h : Finset α → ℝ) : α → ℝ := greedyOn r (envelope h) univ

theorem isBase_canonical (hh : IsSubmodular h) (h0 : h ∅ = 0) :
    IsBase h (canonical r h) := by
  have hb := isBase_greedyOn r (envelope_submodular hh) ((envelope_empty h).trans h0)
  exact ⟨fun S => (hb.1 S).trans (envelope_le hh S), hb.2.trans (envelope_univ h)⟩

/-- Increasing differences can only raise the price of each coordinate. -/
theorem canonical_mono (hh : IsSubmodular h) (hd : Monotone (fun S => h' S - h S)) (i : α) :
    canonical r h i ≤ canonical r h' i := by
  let T := univ.filter fun j => r j < r i
  have he := envelope_difference hh hd (subset_insert i T)
  change envelope h (insert i T) - envelope h T ≤ envelope h' (insert i T) - envelope h' T
  linarith only [he]

section Interpolation
variable {C L R X Y : Finset α}

omit [Fintype α] in
theorem lower_uncross (hh : IsSubmodular h) (hAB : A ⊆ B) (hX : X ⊆ A) (hY : Y ⊆ B)
    (heX : lower h A = h X) (heY : lower h B = h Y) :
    lower h A = h (X ∩ Y) ∧ lower h B = h (X ∪ Y) := by
  have hi : lower h A ≤ h (X ∩ Y) := lower_le h (inter_subset_left.trans hX)
  have hu : lower h B ≤ h (X ∪ Y) := lower_le h (union_subset (hX.trans hAB) hY)
  constructor <;> linarith only [heX, heY, hi, hu, hh X Y]

theorem upper_uncross (hh : IsSubmodular h) (hAB : A ⊆ B) (hX : A ⊆ X) (hY : B ⊆ Y)
    (heX : upper h A = h X) (heY : upper h B = h Y) :
    upper h A = h (X ∩ Y) ∧ upper h B = h (X ∪ Y) := by
  have hi : upper h A ≤ h (X ∩ Y) := upper_le h (subset_inter hX (hAB.trans hY))
  have hu : upper h B ≤ h (X ∪ Y) := upper_le h (hY.trans subset_union_right)
  constructor <;> linarith only [heX, heY, hi, hu, hh X Y]

omit [Fintype α] in
/-- Optimal subsets at two nested endpoints admit a nested optimum at any intermediate set. -/
theorem lower_midpoint (hh : IsSubmodular h) (hAB : A ⊆ B) (hBC : B ⊆ C)
    (hL : L ⊆ A) (hR : R ⊆ C) (hLR : L ⊆ R)
    (heL : lower h A = h L) (heR : lower h C = h R) :
    ∃ M, M ⊆ B ∧ L ⊆ M ∧ M ⊆ R ∧ lower h B = h M := by
  obtain ⟨T, ht, he⟩ := exists_lower h B
  have hu := (lower_uncross hh hAB hL ht heL he).2
  have hsub : L ∪ T ⊆ B := union_subset (hL.trans hAB) ht
  exact ⟨(L ∪ T) ∩ R, inter_subset_left.trans hsub, subset_inter subset_union_left hLR,
    inter_subset_right, (lower_uncross hh hBC hsub hR hu heR).1⟩

/-- Optimal extensions at two nested endpoints admit a nested optimum at any intermediate set. -/
theorem upper_midpoint (hh : IsSubmodular h) (hAB : A ⊆ B) (hBC : B ⊆ C)
    (hL : A ⊆ L) (hR : C ⊆ R) (hLR : L ⊆ R)
    (heL : upper h A = h L) (heR : upper h C = h R) :
    ∃ M, B ⊆ M ∧ L ⊆ M ∧ M ⊆ R ∧ upper h B = h M := by
  obtain ⟨T, ht, he⟩ := exists_upper h B
  have hu := (upper_uncross hh hAB hL ht heL he).2
  have hsub : B ⊆ L ∪ T := ht.trans subset_union_right
  exact ⟨(L ∪ T) ∩ R, subset_inter hsub (hBC.trans hR), subset_inter subset_union_left hLR,
    inter_subset_right, (upper_uncross hh hBC hsub hR hu heR).1⟩

end Interpolation

variable {X : Finset α} {i : α}

/-- An element of any minimizer can always be included in an optimal extension. -/
theorem upper_insert_of_mem (hh : IsSubmodular h) (hX : IsMinimizer h X) (hi : i ∈ X)
    (S : Finset α) : upper h (insert i S) = upper h S := by
  obtain ⟨T, ht, he⟩ := exists_upper h S
  have heX := (upper_empty h).trans (minValue_eq hX)
  have hu := (upper_uncross hh (empty_subset S) (empty_subset X) ht heX he).2
  have hsub : insert i S ⊆ X ∪ T :=
    insert_subset (mem_union_left _ hi) (ht.trans subset_union_right)
  exact le_antisymm ((upper_le h hsub).trans hu.ge) (upper_monotone h (subset_insert i S))

/-- An element missing from any minimizer can always be left out of an optimal subset. -/
theorem lower_insert_of_notMem (hh : IsSubmodular h) (hX : IsMinimizer h X) (hi : i ∉ X)
    (S : Finset α) : lower h (insert i S) = lower h S := by
  obtain ⟨T, ht, he⟩ := exists_lower h (insert i S)
  have heX := (lower_univ h).trans (minValue_eq hX)
  have he' := (lower_uncross hh (subset_univ _) ht (subset_univ X) he heX).1
  have hi' : i ∉ T ∩ X := fun hm => hi (mem_inter.mp hm).2
  have hsub : T ∩ X ⊆ S := (subset_insert_iff_of_notMem hi').mp (inter_subset_left.trans ht)
  exact le_antisymm (lower_antitone h (subset_insert i S)) ((lower_le h hsub).trans he'.ge)

theorem canonical_split (h : Finset α → ℝ) (i : α) :
    canonical r h i = greedyOn r (upper h) univ i + greedyOn r (lower h) univ i := by
  simp only [canonical, greedyOn, envelope]
  ring

theorem canonical_of_mem (hh : IsSubmodular h) (hX : IsMinimizer h X) (hi : i ∈ X) :
    canonical r h i = greedyOn r (lower h) univ i := by
  simp only [canonical_split, greedyOn, upper_insert_of_mem hh hX hi, sub_self, zero_add]

theorem canonical_of_notMem (hh : IsSubmodular h) (hX : IsMinimizer h X) (hi : i ∉ X) :
    canonical r h i = greedyOn r (upper h) univ i := by
  simp only [canonical_split, greedyOn, lower_insert_of_notMem hh hX hi, sub_self, add_zero]

theorem canonical_nonpos (hh : IsSubmodular h) (hX : IsMinimizer h X) (hi : i ∈ X) :
    canonical r h i ≤ 0 := by
  rw [canonical_of_mem r hh hX hi]
  exact sub_nonpos.mpr (lower_antitone h (subset_insert _ _))

theorem canonical_nonneg (hh : IsSubmodular h) (hX : IsMinimizer h X) (hi : i ∉ X) :
    0 ≤ canonical r h i := by
  rw [canonical_of_notMem r hh hX hi]
  exact sub_nonneg.mpr (upper_monotone h (subset_insert _ _))

/-- Every minimizer is tight for the same sign base, including when there are ties. -/
theorem canonical_tight (hh : IsSubmodular h) (h0 : h ∅ = 0) (hX : IsMinimizer h X) :
    ∑ i ∈ X, canonical r h i = h X := by
  calc
    _ = ∑ i ∈ X, greedyOn r (lower h) univ i :=
      sum_congr rfl fun _ hi => canonical_of_mem r hh hX hi
    _ = ∑ i, greedyOn r (lower h) univ i := by
      apply sum_subset (subset_univ X)
      intro i _ hi
      simp only [greedyOn, lower_insert_of_notMem hh hX hi, sub_self]
    _ = h X := by rw [sum_greedyOn, lower_univ, lower_empty, h0, sub_zero, minValue_eq hX]

/-- The two greedy summands are exactly the positive part and minus the negative part. -/
theorem canonical_parts (hh : IsSubmodular h) (i : α) :
    max (-(canonical r h i)) 0 = -(greedyOn r (lower h) univ i) ∧
    max (canonical r h i) 0 = greedyOn r (upper h) univ i := by
  obtain ⟨X, hX⟩ := exists_minimizer h
  by_cases hi : i ∈ X
  · have hc := canonical_nonpos r hh hX hi
    rw [max_eq_left (neg_nonneg.mpr hc), max_eq_right hc, canonical_of_mem r hh hX hi]
    simp only [greedyOn, upper_insert_of_mem hh hX hi, sub_self, and_self]
  · have hc := canonical_nonneg r hh hX hi
    rw [max_eq_right (neg_nonpos.mpr hc), max_eq_left hc, canonical_of_notMem r hh hX hi]
    simp only [greedyOn, lower_insert_of_notMem hh hX hi, sub_self, neg_zero, and_self]

theorem negative_mass (hh : IsSubmodular h) (h0 : h ∅ = 0) :
    ∑ i, max (-(canonical r h i)) 0 = -minValue h := by
  calc
    _ = ∑ i, -(greedyOn r (lower h) univ i) := sum_congr rfl fun i _ => (canonical_parts r hh i).1
    _ = -minValue h := by rw [sum_neg_distrib, sum_greedyOn, lower_univ, lower_empty, h0, sub_zero]

theorem positive_mass (hh : IsSubmodular h) :
    ∑ i, max (canonical r h i) 0 = h univ - minValue h := by
  calc
    _ = ∑ i, greedyOn r (upper h) univ i := sum_congr rfl fun i _ => (canonical_parts r hh i).2
    _ = h univ - minValue h := by rw [sum_greedyOn, upper_univ, upper_empty]

/-- The algebraic assertions of the monotone sign base lemma. The same vector works for
all minimizing sets, all offsets of the comparison table, and all ties in the minima. -/
theorem monotone_sign_base (hh : IsSubmodular h) (h0 : h ∅ = 0) :
    IsBase h (canonical r h) ∧
    (∑ i, max (-(canonical r h i)) 0) = -minValue h ∧
    (∑ i, max (canonical r h i) 0) = h univ - minValue h ∧
    (∀ X, IsMinimizer h X →
      (∑ i ∈ X, canonical r h i) = h X ∧
      (∀ i ∈ X, canonical r h i ≤ 0) ∧ (∀ i ∉ X, 0 ≤ canonical r h i)) ∧
    ∀ h' : Finset α → ℝ, Monotone (fun S => h' S - h S) →
      ∀ i, canonical r h i ≤ canonical r h' i :=
  ⟨isBase_canonical r hh h0, negative_mass r hh h0, positive_mass r hh,
    fun _ hX => ⟨canonical_tight r hh h0 hX, fun _ hi => canonical_nonpos r hh hX hi,
      fun _ hi => canonical_nonneg r hh hX hi⟩,
    fun _ hd => canonical_mono r hh hd⟩

section Atom
variable {γ : Type*} [DecidableEq γ] (e : α ↪ γ) {f : Finset γ → ℝ} {P Q : Finset γ}

/-- The normalized minor on an atom embedded by `e`, with prefix `P`. -/
def minor (f : Finset γ → ℝ) (P : Finset γ) (S : Finset α) : ℝ :=
  f (P ∪ S.map e) - f P

omit [Fintype α] [DecidableEq α] in
@[simp] theorem minor_empty (f : Finset γ → ℝ) (P : Finset γ) : minor e f P ∅ = 0 := by
  simp [minor]

omit [Fintype α] in
theorem minor_submodular (hf : IsSubmodular f) (P : Finset γ) : IsSubmodular (minor e f P) := by
  intro A B
  unfold minor
  rw [map_union, map_inter, union_union_distrib_left, union_inter_distrib_left]
  linarith only [hf (P ∪ A.map e) (P ∪ B.map e)]

omit [DecidableEq α] in
theorem minor_difference (hf : IsSubmodular f) (hPQ : P ⊆ Q)
    (hd : Disjoint Q (univ.map e)) :
    Monotone (fun S => minor e f P S - minor e f Q S) := by
  intro A B hAB
  have hm : A.map e ⊆ B.map e := map_subset_map.mpr hAB
  have hdB : Disjoint Q (B.map e) :=
    disjoint_of_subset_right (map_subset_map.mpr (subset_univ B)) hd
  have hu : P ∪ B.map e ∪ (Q ∪ A.map e) = Q ∪ B.map e := by
    rw [union_union_union_comm, union_eq_right.mpr hPQ, union_eq_left.mpr hm]
  have hi : (P ∪ B.map e) ∩ (Q ∪ A.map e) = P ∪ A.map e := by
    rw [union_inter_distrib_right, inter_eq_left.mpr (hPQ.trans subset_union_left),
      inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp hdB.symm, empty_union,
      inter_eq_right.mpr hm]
  have hsub := hf (P ∪ B.map e) (Q ∪ A.map e)
  rw [hu, hi] at hsub
  unfold minor
  linarith only [hsub]

theorem isBase_minor (hf : IsSubmodular f) (P : Finset γ) :
    IsBase (minor e f P) (canonical r (minor e f P)) :=
  isBase_canonical r (minor_submodular e hf P) (minor_empty e f P)

/-- Removing predecessors weakly raises every internal price. The total increase is
the four-corner mass, and when this mass vanishes all the prices stay fixed. -/
theorem move_atom_earlier (hf : IsSubmodular f) (hPQ : P ⊆ Q)
    (hd : Disjoint Q (univ.map e)) :
    (∀ i, canonical r (minor e f Q) i ≤ canonical r (minor e f P) i) ∧
    (∑ i, (canonical r (minor e f P) i - canonical r (minor e f Q) i)) =
      f (P ∪ univ.map e) + f Q - f P - f (Q ∪ univ.map e) ∧
    (f (P ∪ univ.map e) + f Q - f P - f (Q ∪ univ.map e) = 0 →
      canonical r (minor e f P) = canonical r (minor e f Q)) := by
  have hm := canonical_mono r (minor_submodular e hf Q) (minor_difference e hf hPQ hd)
  have hsum : (∑ i, (canonical r (minor e f P) i - canonical r (minor e f Q) i)) =
      f (P ∪ univ.map e) + f Q - f P - f (Q ∪ univ.map e) := by
    rw [sum_sub_distrib, (isBase_minor r e hf P).2, (isBase_minor r e hf Q).2]
    unfold minor
    ring
  refine ⟨hm, hsum, fun hz => ?_⟩
  have he := (sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hm i))).mp (hsum.trans hz)
  exact funext fun i => sub_eq_zero.mp (he i (mem_univ i))

end Atom

end
end SFM.SignBase
