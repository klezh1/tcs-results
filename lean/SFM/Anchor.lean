module
public import SFM.Centering
public import SFM.PermutationClock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Anchor partitions and the lower pressure estimate

The partition uses a uniform permutation and a finite uniform radius. Radii
are spaced by twice the scale. For a pair closer than that spacing, each
candidate first center has at most one separating radius. Uniform priorities
and a harmonic sum therefore suffice for the separation estimate.

The partitions are analytical random choices. They are independent of the
transcript and use no additional table entries.
-/

@[expose] public section

noncomputable section

namespace SFM.Anchor

open Finset Pressure Posterior Centering

variable {α : Type*}

/-! ## The harmonic estimate, including tied distances -/

/-- All potential centers at least as close to the pair as `z`. -/
def earlier (V : Finset α) (g : α → ℝ) (z : α) : Finset α :=
  V.filter fun u ↦ g u ≤ g z

theorem mem_earlier {z : α} {V : Finset α} (hz : z ∈ V) (g : α → ℝ) :
    z ∈ earlier V g z := mem_filter.mpr ⟨hz, le_rfl⟩

theorem reciprocal_rank_sum [DecidableEq α] (V : Finset α) (g : α → ℝ) :
    ∑ z ∈ V, 1 / ((earlier V g z).card : ℝ) ≤
      ∑ k ∈ range V.card, 1 / ((k : ℝ) + 1) := by
  induction V using induction_on_max_value g with
  | empty => simp
  | insert z V hz hmax ih =>
    have hall : earlier (insert z V) g z = insert z V := by
      refine filter_eq_self.mpr ?_
      intro u hu
      rcases mem_insert.mp hu with rfl | h
      · exact le_rfl
      · exact hmax _ h
    rw [sum_insert hz, hall, card_insert_of_notMem hz, sum_range_succ, Nat.cast_add,
      Nat.cast_one, add_comm]
    refine add_le_add (le_trans (sum_le_sum ?_) ih) le_rfl
    intro u hu
    have hp : 0 < ((earlier V g u).card : ℝ) := by
      exact_mod_cast card_pos.mpr ⟨u, mem_earlier hu g⟩
    exact one_div_le_one_div_of_le hp (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ (subset_insert _ _))))

theorem harmonic_rank [DecidableEq α] (V : Finset α) (g : α → ℝ) :
    (∑ z ∈ V, 1 / ((earlier V g z).card : ℝ)) ≤ (Nat.clog 2 V.card : ℝ) + 1 := by
  have h := PermutationClock.harmonic_bound V.card
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 1 / ((i : ℝ) + 1))] at h
  exact (reciprocal_rank_sum V g).trans h

/-! ## Uniform priority orders -/

section Priorities

variable [Fintype α]

/-- Turn a permutation into distinct priorities, using a fixed enumeration. -/
def priority (π : Equiv.Perm α) (x : α) : Fin (Fintype.card α) :=
  Fintype.equivFin α (π x)

theorem priority_injective (π : Equiv.Perm α) : Function.Injective (priority π) :=
  (Fintype.equivFin α).injective.comp π.injective

/-- Indicator that `x` is first within a specified candidate set. -/
def first (V : Finset α) (π : Equiv.Perm α) (x : α) : ℝ :=
  if ∀ y ∈ V, priority π x ≤ priority π y then 1 else 0

theorem first_nonneg (V : Finset α) (π : Equiv.Perm α) (x : α) : 0 ≤ first V π x := by
  unfold first
  split <;> norm_num

theorem unique_first {V : Finset α} (hv : V.Nonempty) (π : Equiv.Perm α) :
    ∑ x ∈ V, first V π x = 1 := by
  obtain ⟨x, hx, he⟩ := exists_min_image V (priority π) hv
  rw [sum_eq_single_of_mem x hx, first, ite_eq_left he]
  intro y hy hne
  rw [first, ite_eq_right]
  exact fun h ↦ hne (priority_injective π (le_antisymm (h x hx) (he y hy)))

variable [DecidableEq α]

def exchangeLabels (x y : α) : Equiv.Perm (Equiv.Perm α) where
  toFun π := (Equiv.swap x y).trans π
  invFun π := (Equiv.swap x y).trans π
  left_inv π := Equiv.ext fun _ ↦ by simp
  right_inv π := Equiv.ext fun _ ↦ by simp

theorem first_swap {V : Finset α} {x y : α} (hx : x ∈ V) (hy : y ∈ V) (π : Equiv.Perm α) :
    first V (exchangeLabels x y π) x = first V π y := by
  have hs (w : α) (hw : w ∈ V) : Equiv.swap x y w ∈ V := by
    rw [Equiv.swap_apply_def]
    split
    · exact hy
    split
    · exact hx
    · exact hw
  have he (u : α) : priority (exchangeLabels x y π) u = priority π (Equiv.swap x y u) := rfl
  have hiff : (∀ u ∈ V, priority (exchangeLabels x y π) x ≤ priority (exchangeLabels x y π) u) ↔
      ∀ u ∈ V, priority π y ≤ priority π u := by
    simp only [he, Equiv.swap_apply_left]
    constructor
    · intro h u hu
      simpa only [Equiv.swap_apply_self] using h _ (hs u hu)
    · exact fun h u hu ↦ h _ (hs u hu)
  by_cases h : ∀ u ∈ V, priority π y ≤ priority π u
  · rw [first, first, ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [first, first, ite_eq_right (hiff.not.mpr h), ite_eq_right h]

/-- The first member of any nonempty fixed candidate set is uniform on it. -/
theorem first_count {V : Finset α} {x : α} (hx : x ∈ V) :
    (∑ π : Equiv.Perm α, first V π x) =
      (Fintype.card (Equiv.Perm α) : ℝ) * (1 / (V.card : ℝ)) := by
  have hs (y : α) (hy : y ∈ V) :
      ∑ π : Equiv.Perm α, first V π x = ∑ π : Equiv.Perm α, first V π y := by
    rw [← Equiv.sum_comp (exchangeLabels x y) (fun π ↦ first V π x)]
    exact sum_congr rfl fun π _ ↦ first_swap hx hy π
  have htotal : (V.card : ℝ) * (∑ π : Equiv.Perm α, first V π x) =
      Fintype.card (Equiv.Perm α) := by
    calc
      _ = ∑ _y ∈ V, ∑ π : Equiv.Perm α, first V π x := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ y ∈ V, ∑ π : Equiv.Perm α, first V π y := sum_congr rfl hs
      _ = _ := by
        rw [sum_comm]
        simp only [unique_first (show V.Nonempty from ⟨x, hx⟩), sum_const, card_univ,
          nsmul_eq_mul, mul_one]
  have hp : (V.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr ⟨x, hx⟩
  rw [← mul_div_assoc, mul_one, eq_div_iff hp, mul_comm]
  exact htotal

end Priorities

/-! ## Finite partitions from priorities and radii -/

variable {V : Finset α} {d : α → α → ℝ}

/-- Only distances on the chosen anchor set enter the construction. -/
structure Geometry (V : Finset α) (d : α → α → ℝ) : Prop where
  nonempty : V.Nonempty
  self : ∀ i ∈ V, d i i = 0
  symm : ∀ i ∈ V, ∀ j ∈ V, d i j = d j i
  triangle : ∀ i ∈ V, ∀ j ∈ V, ∀ k ∈ V, d i k ≤ d i j + d j k

section Construction

variable [DecidableEq α] [Fintype α] (h : Geometry V d) {r : ℝ} (hr : 0 ≤ r)

include h hr in
omit [DecidableEq α] [Fintype α] in
theorem candidates {i : α} (hi : i ∈ V) :
    (V.filter (fun z ↦ d i z ≤ r)).Nonempty :=
  ⟨i, mem_filter.mpr ⟨hi, (h.self i hi).le.trans hr⟩⟩

/-- First eligible center in a uniform priority order. -/
def select (π : Equiv.Perm α) (i : α) : α :=
  if hi : i ∈ V then
    Classical.choose (exists_min_image _ (priority π) (candidates h hr hi))
  else i

theorem select_spec (π : Equiv.Perm α) {i : α} (hi : i ∈ V) :
    select h hr π i ∈ V ∧ d i (select h hr π i) ≤ r ∧
      ∀ z ∈ V, d i z ≤ r → priority π (select h hr π i) ≤ priority π z := by
  have he := Classical.choose_spec (exists_min_image _ (priority π) (candidates h hr hi))
  rw [select, dite_eq_left hi]
  exact ⟨(mem_filter.mp he.1).1, (mem_filter.mp he.1).2,
    fun z hz hd ↦ he.2 z (mem_filter.mpr ⟨hz, hd⟩)⟩

/-- Group anchors by their first eligible center. Off the anchor set, use
the entire anchor set as a harmless value of the block map. -/
def partition (π : Equiv.Perm α) : Blocks V where
  part i := if i ∈ V then V.filter (fun j ↦ select h hr π j = select h hr π i) else V
  nonempty i := by
    split
    · rename_i hi
      exact ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩
    · exact h.nonempty
  subset i := by
    split
    · exact filter_subset _ _
    · exact Subset.rfl
  self i hi := by rw [ite_eq_left hi]; exact mem_filter.mpr ⟨hi, rfl⟩
  same i hi j hj := by
    rw [ite_eq_left hi] at hj
    obtain ⟨hj, he⟩ := mem_filter.mp hj
    rw [ite_eq_left hi, ite_eq_left hj, he]

theorem diameter (π : Equiv.Perm α) {i j : α} (hi : i ∈ V)
    (hj : j ∈ (partition h hr π).part i) : d i j ≤ 2 * r := by
  simp only [partition, ite_eq_left hi, mem_filter] at hj
  obtain ⟨hz, hi', _⟩ := select_spec h hr π hi
  have hj' := (select_spec h hr π hj.1).2.1
  rw [hj.2, h.symm _ hj.1 _ hz] at hj'
  exact (h.triangle _ hi _ hz _ hj.1).trans (by rw [two_mul]; exact add_le_add hi' hj')

/-- A first center that separates the pair must win its entire weak distance
prefix, and the radius must lie between its two distances. -/
theorem separation_witness (π : Equiv.Perm α) {x y : α} (hx : x ∈ V) (hy : y ∈ V)
    (hs : (partition h hr π).part x ≠ (partition h hr π).part y) :
    ∃ z ∈ V, first (earlier V (fun u ↦ min (d x u) (d y u)) z) π z = 1 ∧
      min (d x z) (d y z) ≤ r ∧ r < max (d x z) (d y z) := by
  let g := fun u ↦ min (d x u) (d y u)
  let W := V.filter fun z ↦ g z ≤ r
  have hxw : x ∈ W :=
    mem_filter.mpr ⟨hx, (min_le_left _ _).trans ((h.self x hx).le.trans hr)⟩
  obtain ⟨z, hz, hfirst⟩ := exists_min_image W (priority π) ⟨x, hxw⟩
  obtain ⟨hzv, hzr⟩ := mem_filter.mp hz
  refine ⟨z, hzv, ?_, hzr, ?_⟩
  · rw [first, ite_eq_left]
    intro v hv
    obtain ⟨hvv, hvz⟩ := mem_filter.mp hv
    exact hfirst v (mem_filter.mpr ⟨hvv, le_trans hvz hzr⟩)
  · by_contra! hn
    obtain ⟨hl, hu⟩ := max_le_iff.mp hn
    obtain ⟨h₁, h₂, h₃⟩ := select_spec h hr π hx
    obtain ⟨h₄, h₅, h₆⟩ := select_spec h hr π hy
    have hxl : select h hr π x = z := priority_injective π
      (le_antisymm (h₃ z hzv hl) (hfirst _ (mem_filter.mpr ⟨h₁, (min_le_left _ _).trans h₂⟩)))
    have hyl : select h hr π y = z := priority_injective π
      (le_antisymm (h₆ z hzv hu) (hfirst _ (mem_filter.mpr ⟨h₄, (min_le_right _ _).trans h₅⟩)))
    exact hs (by simp only [partition, ite_eq_left hx, ite_eq_left hy, hxl, hyl])

end Construction

/-! ## The finite radius law -/

variable {m : ℕ} {t a : ℝ}

/-- A finite common radius. The spacing is twice the current scale. -/
def radius (a t : ℝ) (k : Fin m) : ℝ := a + 2 * t * (k.val : ℝ)

theorem radius_nonneg (ha : 0 ≤ a) (ht : 0 < t) (k : Fin m) : 0 ≤ radius a t k := by
  unfold radius
  positivity

theorem radius_le (hw : 2 * t * m ≤ a) (ht : 0 < t) (k : Fin m) : radius a t k ≤ 2 * a := by
  have hk : (k.val : ℝ) ≤ m := by exact_mod_cast k.isLt.le
  unfold radius
  linarith only [hw, mul_le_mul_of_nonneg_left hk (show 0 ≤ 2 * t by positivity)]

theorem radius_step (ht : 0 < t) {k l : Fin m} (h : k < l) :
    radius a t k + 2 * t ≤ radius a t l := by
  have hl : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast (show k.val + 1 ≤ l.val from h)
  unfold radius
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * t by positivity)]

theorem radius_count (a : ℝ) (m : ℕ) (ht : 0 < t) {l u : ℝ} (hu : u ≤ l + 2 * t) :
    (∑ k : Fin m, if l ≤ radius a t k ∧ radius a t k < u then (1 : ℝ) else 0) ≤ 1 := by
  rw [sum_boole]
  apply Nat.cast_le_one.mpr
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hil, hiu⟩ := (mem_filter.mp hi).2
  obtain ⟨hjl, hju⟩ := (mem_filter.mp hj).2
  rcases lt_trichotomy i j with h | h | h
  · linarith only [hil, hju, hu, radius_step (a := a) ht h]
  · exact h
  · linarith only [hjl, hiu, hu, radius_step (a := a) ht h]

theorem Geometry.close_interval (h : Geometry V d) {x y z : α}
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (hd : d x y < 2 * t) :
    max (d x z) (d y z) ≤ min (d x z) (d y z) + 2 * t := by
  have hl := h.triangle _ hx _ hy _ hz
  have hr := h.triangle _ hy _ hx _ hz
  rw [h.symm _ hy _ hx] at hr
  rcases le_total (d x z) (d y z) with hm | hm
  · rw [max_eq_right hm, min_eq_left hm]
    linarith only [hr, hd]
  · rw [max_eq_left hm, min_eq_right hm]
    linarith only [hl, hd]

section Radii

variable [DecidableEq α] [Fintype α]

/-- The number of separating permutation-radius pairs is at most the
permutation count times a harmonic sum, with no factor for the radius count. -/
theorem separating_pairs (h : Geometry V d) (ha : 0 ≤ a) (ht : 0 < t) (m : ℕ)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) (hd : d x y < 2 * t) :
    (∑ π : Equiv.Perm α, ∑ k : Fin m,
      if (partition h (radius_nonneg ha ht k) π).part x ≠
        (partition h (radius_nonneg ha ht k) π).part y then (1 : ℝ) else 0) ≤
      (Fintype.card (Equiv.Perm α) : ℝ) * ((Nat.clog 2 V.card : ℝ) + 1) := by
  let g (z : α) := min (d x z) (d y z)
  let f (π : Equiv.Perm α) (z : α) := first (earlier V g z) π z
  let r (k : Fin m) (z : α) : ℝ :=
    if g z ≤ radius a t k ∧ radius a t k < max (d x z) (d y z) then 1 else 0
  have hr (z : α) (hz : z ∈ V) : ∑ k, r k z ≤ 1 :=
    radius_count a m ht (h.close_interval hx hy hz hd)
  have hn (π : Equiv.Perm α) (k : Fin m) (z : α) : 0 ≤ f π z * r k z := by
    refine mul_nonneg (first_nonneg _ _ _) ?_
    unfold r
    split <;> norm_num
  calc
    _ ≤ ∑ π, ∑ k, ∑ z ∈ V, f π z * r k z := by
      refine sum_le_sum fun π _ ↦ sum_le_sum fun k _ ↦ ?_
      split
      · rename_i hs
        obtain ⟨z, hz, hf, hr⟩ := separation_witness h (radius_nonneg ha ht k) π hx hy hs
        refine le_trans ?_ (single_le_sum (f := fun u ↦ f π u * r k u) (fun u _ ↦ hn π k u) hz)
        change 1 ≤ first (earlier V g z) π z * r k z
        unfold r
        rw [show first (earlier V g z) π z = 1 from hf, ite_eq_left hr, one_mul]
      · exact sum_nonneg fun z _ ↦ hn π k z
    _ ≤ ∑ π, ∑ z ∈ V, f π z := by
      refine sum_le_sum ?_
      intro π _
      rw [sum_comm]
      refine sum_le_sum ?_
      intro z hz
      rw [← mul_sum]
      exact mul_le_of_le_one_right (first_nonneg _ _ _) (hr z hz)
    _ = (Fintype.card (Equiv.Perm α) : ℝ) * (∑ z ∈ V, 1 / ((earlier V g z).card : ℝ)) := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun z hz ↦ first_count (mem_earlier hz g)
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_rank V g) (Nat.cast_nonneg _)

/-- A distribution on partitions of diameter at most `4a`. Whenever
`d x y < 2t`, the separation probability is at most one half. For example
take `m = 2(1 + ⌈log₂ |V|⌉)` radii and `a ≥ 2tm`. -/
theorem finite_partition (h : Geometry V d) (ht : 0 < t)
    (hm : 2 * ((Nat.clog 2 V.card : ℝ) + 1) ≤ m) (hw : 2 * t * m ≤ a) :
    ∃ (p : Row (univ : Finset (Equiv.Perm α × Fin m))) (b : Equiv.Perm α × Fin m → Blocks V),
      (∀ o, ∀ i ∈ V, ∀ j ∈ (b o).part i, d i j ≤ 4 * a) ∧
      ∀ x ∈ V, ∀ y ∈ V, d x y < 2 * t →
        p.avg (fun o ↦ if (b o).part x ≠ (b o).part y then 1 else 0) ≤ 1 / 2 := by
  have hm' : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
  have ha : 0 ≤ a := le_trans (by positivity) hw
  have hn : 0 < (Fintype.card (Equiv.Perm α) : ℝ) := by exact_mod_cast Fintype.card_pos
  let N := (Fintype.card (Equiv.Perm α) : ℝ) * (m : ℝ)
  have hN : 0 < N := mul_pos hn hm'
  let p : Row (univ : Finset (Equiv.Perm α × Fin m)) :=
    { coeff := fun _ ↦ N⁻¹
      nonneg := fun _ _ ↦ (inv_pos.mpr hN).le
      total := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        exact mul_inv_cancel₀ hN.ne' }
  let b (o : Equiv.Perm α × Fin m) := partition h (radius_nonneg ha ht o.2) o.1
  refine ⟨p, b, ?_, ?_⟩
  · intro o i hi j hj
    have hdiam := diameter h (radius_nonneg ha ht o.2) o.1 hi hj
    linarith only [hdiam, radius_le hw ht o.2]
  · intro x hx y hy hd
    unfold Row.avg
    change (∑ o : Equiv.Perm α × Fin m, N⁻¹ *
      (if (b o).part x ≠ (b o).part y then (1 : ℝ) else 0)) ≤ 1 / 2
    rw [← mul_sum, ← div_eq_inv_mul, div_le_iff₀ hN, Fintype.sum_prod_type]
    refine le_trans (separating_pairs h ha ht m hx hy hd) ?_
    unfold N
    linarith only [mul_le_mul_of_nonneg_left hm hn.le]

end Radii

/-! ## Coefficients on a fixed partition -/

open Interleave

variable [DecidableEq α]

/-- Binary bit minus the average in the anchor's own part. -/
def value (b : Blocks V) (X : Finset α) (i : α) : ℝ :=
  bit X i - (b.row i).avg (bit X)

theorem value_bound (b : Blocks V) (X : Finset α) (i : α) : |value b X i| ≤ 1 := by
  have h := (b.row i).avg_between (g := bit X) fun v _ ↦ ⟨bit_nonneg X v, bit_le_one X v⟩
  rw [value, abs_sub_le_iff]
  exact ⟨(sub_le_self _ h.1).trans (bit_le_one X i), (sub_le_self _ (bit_nonneg X i)).trans h.2⟩

/-- Pointwise squared norm from the hard matching hypothesis. Charging
both ends of a maximal matching loses only a constant factor. -/
theorem value_norm (b : Blocks V) (X : Finset α) (d : α → α → ℝ) {r K : ℝ}
    (hdiam : ∀ i ∈ V, ∀ j ∈ b.part i, d i j ≤ r)
    (hm : ∀ k, HasMatching (fun i j ↦ d i j ≤ r ∧ bit X i ≠ bit X j) V k → (k : ℝ) ≤ K) :
    ∑ i ∈ V, value b X i ^ 2 ≤ 4 * K := by
  have hcol (j : α) (hj : j ∈ V) : ∑ i ∈ V, (b.row i).coeff j ≤ 1 := by
    rw [← (b.row j).total]
    exact (sum_congr rfl fun i hi ↦ b.symmetric i hi j hj).le
  have hsup (i : α) (hi : i ∈ V) (j : α) (_ : j ∈ V) (h : r < d i j) :
      (b.row i).coeff j = 0 := by
    have hn : j ∉ b.part i := fun he ↦ (not_le.mpr h) (hdiam i hi j he)
    simp [Blocks.row, hn]
  exact (centered_norm b.row X d r hcol zero_le_one hsup hm).trans_eq (by ring)

/-- The signed product is nonnegative on different parts and equals the
disagreement indicator on a common part. -/
theorem value_signal (b : Blocks V) (X : Finset α) (x y : α) :
    (1 - if b.part x ≠ b.part y then 1 else 0) * disagreement X x y ≤
      (bit X x - bit X y) * (value b X x - value b X y) := by
  by_cases h : b.part x = b.part y
  · rw [value, value, b.same_row h]
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> norm_num [h, disagreement, bit, hx, hy]
  have hi := (b.row x).avg_between (g := bit X) fun v _ ↦ ⟨bit_nonneg X v, bit_le_one X v⟩
  have hj := (b.row y).avg_between (g := bit X) fun v _ ↦ ⟨bit_nonneg X v, bit_le_one X v⟩
  rw [ite_eq_left h, sub_self, zero_mul]
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;>
    simp only [value, bit, hx, hy, ↓reduceIte] at hi hj ⊢ <;> linarith only [hi.1, hi.2, hj.1, hj.2]

theorem value_signal_error (b : Blocks V) (X : Finset α) (x y : α) (j : ℝ) :
    (1 - if b.part x ≠ b.part y then 1 else 0) * disagreement X x y -
        2 * |j - (bit X x - bit X y)| ≤
      j * (value b X x - value b X y) := by
  have ha : |value b X x - value b X y| ≤ 2 := by
    linarith only [abs_sub (value b X x) (value b X y), value_bound b X x, value_bound b X y]
  have he := mul_le_mul_of_nonneg_left ha (abs_nonneg (j - (bit X x - bit X y)))
  rw [← abs_mul] at he
  linarith only [value_signal b X x y, (abs_le.mp he).1]

variable {β : Type*} {T : Finset β} (p : Row T) (b : β → Blocks V)

/-- Probability of different parts under the analytical partition law. -/
def separation (x y : α) : ℝ :=
  p.avg fun o ↦ if (b o).part x ≠ (b o).part y then 1 else 0

theorem separation_le (x y : α) : separation p b x y ≤ 1 := by
  unfold separation
  exact (p.avg_between fun _ _ ↦ by split <;> norm_num).2

theorem mean_signal (X : Finset α) (x y : α) (j : ℝ) :
    (1 - separation p b x y) * disagreement X x y - 2 * |j - (bit X x - bit X y)| ≤
      p.avg (fun o ↦ j * (value (b o) X x - value (b o) X y)) := by
  have ht := p.avg_mono (g := fun o ↦
    (1 - if (b o).part x ≠ (b o).part y then 1 else 0) * disagreement X x y -
      2 * |j - (bit X x - bit X y)|)
    (k := fun o ↦ j * (value (b o) X x - value (b o) X y))
    (fun o _ ↦ value_signal_error (b o) X x y j)
  rw [Row.avg_sub, Row.avg_const] at ht
  have he : (1 - separation p b x y) * disagreement X x y =
      p.avg (fun o ↦ (1 - if (b o).part x ≠ (b o).part y then 1 else 0) * disagreement X x y) := by
    rw [mul_comm]
    simp_rw [mul_comm _ (disagreement X x y), Row.avg_mul, Row.avg_sub, Row.avg_const]
    rfl
  rw [he]
  exact ht

/-! ## Conditional comparison at the sampled cell -/

variable {ι Ω : Type*} (A : ι → Finset α) (S : Finset Ω) (q : Ω → ℝ)
  (F : Ω → Finset α → ℝ) (X : Ω → Finset α) {Q : Finset α} {i j : ι}
  {x y u v : α} {ω η δ : ℝ}

/-- Replacing the two representatives `x,y` by the two anchors `u,v`
costs the sum of the two same-tile disagreement probabilities. -/
theorem jump_anchor_error (hq : ∀ o ∈ S, 0 ≤ q o) (hf : ∀ o ∈ S, IsSubmodular (F o))
    (hd : Disjoint (A i) (A j)) (hc : ∀ o ∈ S, 0 < cell A (F o) Q i j)
    (hx : ∑ o ∈ S, q o * splitMark (X o) (A i) x ≤ (1 + ω) * η)
    (hy : ∑ o ∈ S, q o * splitMark (X o) (A j) y ≤ (1 + ω) * η)
    (hu : ∑ o ∈ S, q o * disagreement (X o) x u ≤ (1 + ω) * δ)
    (hv : ∑ o ∈ S, q o * disagreement (X o) y v ≤ (1 + ω) * δ) :
    ∑ o ∈ S, q o * |jump A (F o) (X o) Q i j - (bit (X o) u - bit (X o) v)| ≤
      (1 + ω) * (4 * η + 2 * δ) := by
  have he := mixed_error A S q F X hq hf hd hc hx hy
  calc
    _ ≤ ∑ o ∈ S, q o * (|jump A (F o) (X o) Q i j - (bit (X o) x - bit (X o) y)| +
          (disagreement (X o) x u + disagreement (X o) y v)) := by
      refine sum_le_sum ?_
      intro o ho
      refine mul_le_mul_of_nonneg_left (le_trans (abs_sub_le _ _ _) (add_le_add le_rfl ?_)) (hq o ho)
      rw [show bit (X o) x - bit (X o) y - (bit (X o) u - bit (X o) v) =
        (bit (X o) x - bit (X o) u) - (bit (X o) y - bit (X o) v) by ring]
      exact abs_sub _ _
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib]
      linarith only [he, hu, hv]

/-- One moving side. The raw signal may come from either admissible
mixed-cell case. -/
theorem one_anchor_lower (hq : ∀ o ∈ S, 0 ≤ q o) (hf : ∀ o ∈ S, IsSubmodular (F o))
    (hd : Disjoint (A i) (A j))
    (hu : ∑ o ∈ S, q o * disagreement (X o) x u ≤ (1 + ω) * δ)
    {B : ℝ} (hraw : B ≤ ∑ o ∈ S, q o * (jump A (F o) (X o) Q i j * (2 * bit (X o) x - 1))) :
    B - 2 * ((1 + ω) * δ) ≤
      ∑ o ∈ S, q o * (jump A (F o) (X o) Q i j * (2 * bit (X o) u - 1)) := by
  refine le_trans (sub_le_sub hraw (mul_le_mul_of_nonneg_left hu
    (show (0 : ℝ) ≤ 2 by norm_num))) ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum ?_
  intro o ho
  rw [mul_left_comm (2 : ℝ), ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hq o ho)
  have he := mul_le_mul_of_nonneg_right (abs_jump_le_one A (hf o ho) (X o) Q hd)
    (abs_nonneg (bit (X o) x - bit (X o) u))
  rw [← abs_mul, one_mul] at he
  rw [disagreement]
  linarith only [(abs_le.mp he).2]

/-- The two-sided conditional lower bound. Use the same transcript law for
every scale and average the auxiliary partition independently. The positive
term is clipped below at zero, so the estimate also implies the version
with coefficient one quarter used in `Pressure.combine_scales`. -/
theorem two_anchor_lower (hq : ∀ o ∈ S, 0 ≤ q o) (hf : ∀ o ∈ S, IsSubmodular (F o))
    (hd : Disjoint (A i) (A j)) (hc : ∀ o ∈ S, 0 < cell A (F o) Q i j)
    (hx : ∑ o ∈ S, q o * splitMark (X o) (A i) x ≤ (1 + ω) * η)
    (hy : ∑ o ∈ S, q o * splitMark (X o) (A j) y ≤ (1 + ω) * η)
    (hu : ∑ o ∈ S, q o * disagreement (X o) x u ≤ (1 + ω) * δ)
    (hv : ∑ o ∈ S, q o * disagreement (X o) y v ≤ (1 + ω) * δ)
    (hrel : (1 - ω) * d u v ≤ ∑ o ∈ S, q o * disagreement (X o) u v)
    (ht : 0 ≤ t) (hclose : d u v < 2 * t → separation p b u v ≤ 1 / 2) :
    (if t ≤ d u v ∧ d u v < 2 * t then max 0 ((1 - ω) * t / 2) else 0) -
        (1 + ω) * (8 * η + 4 * δ) ≤
      ∑ o ∈ S, q o * p.avg (fun a ↦ jump A (F o) (X o) Q i j *
        (value (b a) (X o) u - value (b a) (X o) v)) := by
  have he := jump_anchor_error A S q F X hq hf hd hc hx hy hu hv
  have hn : 0 ≤ ∑ o ∈ S, q o * disagreement (X o) u v :=
    sum_nonneg fun o ho ↦ mul_nonneg (hq o ho) (abs_nonneg _)
  have hpos := mul_nonneg (sub_nonneg.mpr (separation_le p b u v)) hn
  have hsig :
      (if t ≤ d u v ∧ d u v < 2 * t then max 0 ((1 - ω) * t / 2) else 0) ≤
        (1 - separation p b u v) * ∑ o ∈ S, q o * disagreement (X o) u v := by
    split
    · rename_i h
      refine max_le hpos ?_
      rcases le_total 0 (1 - ω) with hω | hω
      · linarith only [hrel, mul_le_mul_of_nonneg_left h.1 hω,
          mul_le_mul_of_nonneg_right (hclose h.2) hn]
      · linarith only [hpos, mul_nonpos_of_nonpos_of_nonneg hω ht]
    · exact hpos
  have hupp := mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 2 by norm_num)
  have herr : 2 * ((1 + ω) * (4 * η + 2 * δ)) = (1 + ω) * (8 * η + 4 * δ) := by ring
  rw [herr] at hupp
  refine le_trans (sub_le_sub hsig hupp) ?_
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum ?_
  intro o ho
  rw [mul_left_comm (1 - separation p b u v), mul_left_comm (2 : ℝ), ← mul_sub]
  exact mul_le_mul_of_nonneg_left (mean_signal p b (X o) u v _) (hq o ho)

/-! ## Public choices and numerical consequences -/

/-- A single partition law has all the properties used by the two-sided
test. The law is chosen before the hidden bits or the sampled pair. -/
theorem plan [Fintype α] (h : Geometry V d) (ht : 0 < t)
    (ha : 4 * t * ((Nat.clog 2 V.card : ℝ) + 1) ≤ a) :
    let m := 2 * (Nat.clog 2 V.card + 1)
    ∃ (p : Row (univ : Finset (Equiv.Perm α × Fin m))) (b : Equiv.Perm α × Fin m → Blocks V),
      (∀ o, ∀ Y : Finset α, ∀ i, |value (b o) Y i| ≤ 1) ∧
      (∀ o, ∀ Y : Finset α, ∀ K : ℝ,
        (∀ k, HasMatching (fun i j ↦ d i j ≤ 4 * a ∧ bit Y i ≠ bit Y j) V k → (k : ℝ) ≤ K) →
        ∑ i ∈ V, value (b o) Y i ^ 2 ≤ 4 * K) ∧
      (∀ x ∈ V, ∀ y ∈ V, d x y < 2 * t → separation p b x y ≤ 1 / 2) := by
  let m := 2 * (Nat.clog 2 V.card + 1)
  have hm : (m : ℝ) = 2 * ((Nat.clog 2 V.card : ℝ) + 1) := by simp [m]
  have hw : 2 * t * m ≤ a := by rw [hm]; linarith only [ha]
  obtain ⟨μ, c, hd, hs⟩ := finite_partition h ht hm.ge hw
  exact ⟨μ, c, fun o ↦ value_bound (c o),
    fun o Y _ hmatch ↦ value_norm (c o) Y d (hd o) hmatch, hs⟩

/-- Restriction to any group of distinct anchors preserves the squared-norm
bound. -/
theorem group_norm {n : ℕ} (r : Fin n → α) (hi : Function.Injective r) (hr : ∀ i, r i ∈ V)
    {g : α → ℝ} {K : ℝ} (hg : ∑ i ∈ V, g i ^ 2 ≤ K ^ 2) :
    ∑ i, g (r i) ^ 2 ≤ K ^ 2 := by
  have hs : univ.image r ⊆ V := image_subset_iff.mpr (fun i _ ↦ hr i)
  rw [← sum_image (f := fun i ↦ g i ^ 2) hi.injOn]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ sq_nonneg _)).trans hg

/-- A one-sided estimate with explicit margins. `D` includes both the
within-tile and internal tree errors, and `e` is the upper error per unit
mass. The upper inequality is the output of the permutation argument. -/
theorem one_scale {p Z w : Ω → ℝ} {s D e B M : ℝ}
    (hp : ∀ o ∈ S, 0 ≤ p o) (hp1 : ∑ o ∈ S, p o = 1)
    (hw : ∑ o ∈ S, p o * w o ≤ 1 / 16)
    (hs : 0 ≤ s) (hD : 0 ≤ D) (hM : 0 ≤ M) (he : 8 * (e + 2 * D) ≤ s)
    (hl : ∀ o ∈ S, s / 2 - 2 * s * w o - (1 + w o) * D ≤ Z o)
    (hu : M * (∑ o ∈ S, p o * Z o) ≤ B + M * e) :
    M * s ≤ 4 * B := by
  have ha : s / 2 - 2 * s * (∑ o ∈ S, p o * w o) - (1 + ∑ o ∈ S, p o * w o) * D ≤
      ∑ o ∈ S, p o * Z o := by
    calc
      _ = ∑ o ∈ S, p o * (s / 2 - 2 * s * w o - (1 + w o) * D) := by
        rw [← hp1, ← sum_add_distrib, sum_mul, mul_sum]
        have hx : s / 2 = ∑ o ∈ S, p o * (s / 2) := by rw [← sum_mul, hp1, one_mul]
        calc
          _ = (∑ o ∈ S, p o * (s / 2)) - (∑ o ∈ S, 2 * s * (p o * w o)) -
              ∑ o ∈ S, (p o + p o * w o) * D := by rw [← hx]
          _ = _ := by
            rw [← sum_sub_distrib, ← sum_sub_distrib]
            exact sum_congr rfl fun _ _ ↦ by rw [hp1]; ring
      _ ≤ _ := sum_le_sum fun o ho ↦ mul_le_mul_of_nonneg_left (hl o ho) (hp o ho)
  have ht : s / 4 + e ≤ ∑ o ∈ S, p o * Z o := by
    linarith only [ha, he, hD, mul_le_mul_of_nonneg_left hw hs, mul_le_mul_of_nonneg_right hw hD]
  linarith only [hu, mul_le_mul_of_nonneg_left ht hM]

/-- The clipped positive term from the anchor proof feeds the dyadic
combination estimate even when the relative error exceeds one. -/
theorem two_scales {p d ω : Ω → ℝ} {s D M B e : ℝ} {n : ℕ}
    (hp : ∀ o ∈ S, 0 ≤ p o) (hp1 : ∑ o ∈ S, p o = 1)
    (hω : ∀ o ∈ S, 0 ≤ ω o) (hmean : ∑ o ∈ S, p o * ω o ≤ 1 / 4)
    (hs : 0 < s) (hD : 0 ≤ D) (hd : ∀ o ∈ S, s ≤ d o ∧ d o < s * 2 ^ n)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (he : 0 ≤ e) (hsmall : 32 * (e + 2 * D) ≤ s)
    {Z : ℕ → Ω → ℝ}
    (hlo : ∀ j ∈ range n, ∀ o ∈ S, (if s * 2 ^ j ≤ d o ∧ d o < 2 * (s * 2 ^ j)
      then max 0 ((1 - ω o) * (s * 2 ^ j) / 2) else 0) - (1 + ω o) * D ≤ Z j o)
    (hup : ∀ j ∈ range n, M * (∑ o ∈ S, p o * Z j o) ≤ B * (3 / 2) ^ j + M * e) :
    M * s ≤ 32 * B := by
  refine combine_scales S hp hp1 hω hmean hs hD hd hM hB he hsmall ?_ hup
  intro j hj o ho
  refine le_trans (sub_le_sub ?_ le_rfl) (hlo j hj o ho)
  split
  · rcases le_total ((1 - ω o) * (s * 2 ^ j)) 0 with h | h
    · exact (show (1 - ω o) * (s * 2 ^ j) / 4 ≤ 0 by linarith only [h]).trans (le_max_left _ _)
    · exact (show (1 - ω o) * (s * 2 ^ j) / 4 ≤ (1 - ω o) * (s * 2 ^ j) / 2
        by linarith only [h]).trans (le_max_right _ _)
  · exact le_rfl

end SFM.Anchor

end

