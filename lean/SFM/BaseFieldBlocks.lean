module

public import SFM.BaseFieldSwap

/-!
# A partial terminal crossing as comparisons on run pairs

Restrict the requested interleaving to each pair of groups. Its
prefix is the union of the earlier groups on both sides. Every
inversion is counted exactly once and sees its actual two prefixes.
The identity accepts arbitrary prefix-dependent scan terms.
-/

@[expose] public section
noncomputable section
namespace SFM.Interleave
open Finset

variable {α ι : Type*} [DecidableEq α] (A : ι → Finset α)
    {L R : List ι} {ls rs : List (List ι)} {v : List ι}

/-- A grid of atom pairs as a grid of rectangles. -/
theorem grid_flatten (H : Finset α → ι → ι → ℝ) (P : Finset α) (ls rs : List (List ι)) :
    grid A H P ls.flatten rs.flatten =
      grid (cover A) (fun Q l r ↦ grid A H Q l r) P ls rs := by
  have row (Q : Finset α) (l : List ι) :
      grid A H Q l rs.flatten = scan (cover A) (fun P r ↦ grid A H P l r) Q rs := by
    induction rs generalizing Q with
    | nil => simp [scan]
    | cons r rs ih => rw [List.flatten_cons,grid_append_right,scan,ih]
  induction ls generalizing P with
  | nil => simp
  | cons l ls ih => rw [List.flatten_cons,grid_append_left,grid_cons_left,ih,row]

variable [DecidableEq ι]

theorem filtered_before (p : ι → Bool) (l : List ι) {i j : ι}
    (hi : p i = true) (hj : p j = true) :
    (l.filter p).idxOf j < (l.filter p).idxOf i ↔ l.idxOf j < l.idxOf i := by
  induction l with
  | nil => simp
  | cons k l ih =>
    by_cases hki : k = i
    · subst k
      simp [hi]
    by_cases hkj : k = j
    · subst k
      rw [List.filter_cons_of_pos hj,List.idxOf_cons_ne l hki,
        List.idxOf_cons_ne (l.filter p) hki]
      simp
    rw [List.idxOf_cons_ne l hki,List.idxOf_cons_ne l hkj]
    cases hk : p k with
    | true =>
      rw [List.filter_cons_of_pos hk,List.idxOf_cons_ne (l.filter p) hki,
        List.idxOf_cons_ne (l.filter p) hkj]
      simpa using ih
    | false =>
      rw [List.filter_cons_of_neg (by simp [hk])]
      simpa using ih

theorem filter_group (hn : ls.flatten.Nodup) (hL : L ∈ ls) :
    ls.flatten.filter (fun i ↦ decide (i ∈ L)) = L := by
  induction ls with
  | nil => simp at hL
  | cons l ls ih =>
    rw [List.flatten_cons] at hn ⊢
    obtain ⟨_,ht,hd⟩ := List.nodup_append.mp hn
    rw [List.filter_append]
    rcases List.mem_cons.mp hL with rfl | hL
    · rw [List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
      · intro i hi
        exact fun he ↦ hd i (of_decide_eq_true he) i hi rfl
      · exact fun i hi ↦ by simp [hi]
    · rw [ih ht hL,List.filter_eq_nil_iff.mpr,List.nil_append]
      intro i hi
      exact fun he ↦ hd i hi i (List.mem_flatten.mpr ⟨L,hL,of_decide_eq_true he⟩) rfl

/-- The requested interleaving restricted to one pair. -/
def pairOrder (v L R : List ι) := v.filter (fun i ↦ decide (i ∈ L ∨ i ∈ R))

theorem pairOrder_sides (p : ι → Bool) (hn : v.Nodup) (hl : v.filter p = ls.flatten)
    (hr : v.filter (fun i ↦ !p i) = rs.flatten) (hL : L ∈ ls) (hR : R ∈ rs) :
    (pairOrder v L R).filter p = L ∧
      (pairOrder v L R).filter (fun i ↦ !p i) = R := by
  have hp (i : ι) (hi : i ∈ L) : p i = true := by
    have h : i ∈ ls.flatten := List.mem_flatten.mpr ⟨L,hL,hi⟩
    exact (List.mem_filter.mp (hl.symm ▸ h : i ∈ v.filter p)).2
  have hq (i : ι) (hi : i ∈ R) : (!p i) = true := by
    have h : i ∈ rs.flatten := List.mem_flatten.mpr ⟨R,hR,hi⟩
    exact (List.mem_filter.mp (hr.symm ▸ h : i ∈ v.filter (fun x ↦ !p x))).2
  have hnl : ls.flatten.Nodup := hl ▸ hn.filter p
  have hnr : rs.flatten.Nodup := hr ▸ hn.filter _
  constructor
  · refine Eq.trans ?_ (filter_group hnl hL)
    rw [pairOrder,← hl,List.filter_filter,List.filter_filter]
    refine List.filter_congr ?_
    intro i _
    by_cases hi : i ∈ R
    · have hi' := hq i hi
      cases he : p i <;> simp [he] at hi' ⊢
    · simp [hi,Bool.and_comm]
  · refine Eq.trans ?_ (filter_group hnr hR)
    rw [pairOrder,← hr,List.filter_filter,List.filter_filter]
    refine List.filter_congr ?_
    intro i _
    by_cases hi : i ∈ L
    · simp [hp i hi]
    · simp [hi,Bool.and_comm]

theorem pair_change (F : Finset α → ι → ℝ) (Q : Finset α) (p : ι → Bool)
    (hn : v.Nodup) (hl : v.filter p = ls.flatten)
    (hr : v.filter (fun i ↦ !p i) = rs.flatten) (hL : L ∈ ls) (hR : R ∈ rs) :
    scan A F Q (pairOrder v L R) - scan A F Q (L ++ R) =
      grid A (inversions (exchange A F) v) Q L R := by
  obtain ⟨h₁,h₂⟩ := pairOrder_sides p hn hl hr hL hR
  have hn' : (pairOrder v L R).Nodup := hn.filter _
  have he := stable_change A F Q p hn'
  rw [h₁,h₂] at he
  refine he.trans (grid_congr A Q ?_)
  intro P i hi j hj
  simp only [inversions,pairOrder,filtered_before
    (p := fun x ↦ decide (x ∈ L ∨ x ∈ R)) v (i := i) (j := j) (by simp [hi]) (by simp [hj])]

/-- The outer grid selects one pair of runs, using their actual
earlier sets. Its comparison changes only the order within the pair. -/
theorem stable_blocks (F : Finset α → ι → ℝ) (P : Finset α) (p : ι → Bool)
    (hn : v.Nodup) (hl : v.filter p = ls.flatten)
    (hr : v.filter (fun i ↦ !p i) = rs.flatten) :
    scan A F P v - scan A F P (ls.flatten ++ rs.flatten) =
      grid (cover A) (fun Q L R ↦
        scan A F Q (pairOrder v L R) - scan A F Q (L ++ R)) P ls rs := by
  have he := stable_change A F P p hn
  rw [hl,hr,grid_flatten] at he
  exact he.trans (grid_congr _ P fun Q _ hL _ hR ↦ (pair_change A F Q p hn hl hr hL hR).symm)

/-- The entire interleaving costs at most the full mass times the
maximal span between the two sides. -/
theorem stable_span {f : Finset α → ℝ} (hf : IsSubmodular f) (P : Finset α)
    (p : ι → Bool) (q : ι → ℝ) (hn : v.Nodup)
    (hl : v.filter p = L) (hr : v.filter (fun i ↦ !p i) = R)
    (hd : Disjoint (cover A L) (cover A R)) {B : ℝ} (hb : 0 ≤ B)
    (hq : ∀ i ∈ L, ∀ j ∈ R, |q i - q j| ≤ B) :
    |scan A (price A f q) P v - scan A (price A f q) P (L ++ R)| ≤
      mass f P (cover A L) (cover A R) * B := by
  have he := stable_change A (price A f q) P p hn
  rw [hl,hr] at he
  have ht (Q : Finset α) (i : ι) (hi : i ∈ L) (j : ι) (hj : j ∈ R) :
      |inversions (exchange A (price A f q)) v Q i j| ≤ cell A f Q i j * B := by
    have hc := cell_nonneg A hf hd Q hi hj
    rw [inversions,exchange_price]
    split
    · rw [abs_mul,abs_of_nonneg hc,abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hq i hi j hj) hc
    · rw [abs_zero]
      exact mul_nonneg hc hb
  rw [he,← grid_mass,← Pressure.grid_mul,abs_le,neg_le,← grid_neg]
  exact ⟨grid_mono A _ (fun Q i hi j hj ↦ (neg_le_abs _).trans (ht Q i hi j hj)),
    grid_mono A _ (fun Q i hi j hj ↦ (le_abs_self _).trans (ht Q i hi j hj))⟩

end SFM.Interleave
end

