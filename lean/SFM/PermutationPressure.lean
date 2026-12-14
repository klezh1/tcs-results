module
public import SFM.PermutationMoment
public import SFM.Pressure
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform permutations in the pressure experiment

A group has a fixed set of tiles. Other groups on its moving side and the
entire opposite order are held fixed while this group is permuted. The
first differences of its insertion slacks see exactly the current tile
and the set of earlier tiles. This connects the actual mixed grid to the
permutation identities and moment bounds.

The joint argument below resamples one group at a time in a finite product of
uniform permutations. It uses a common slack budget for the public orders.
-/

@[expose] public section

noncomputable section

namespace SFM.PermutationClock

open Finset Interleave Clock

variable {α ι : Type*} [DecidableEq α] {n : ℕ} (A : ι → Finset α)

/-! ## The slots and their prefix sets -/

/-- One group in the public order `π`, keeping each tile's internal order fixed. -/
def tiles (w : Fin n → List ι) (π : Order n) : List (List ι) :=
  List.ofFn fun h ↦ w (π h)

theorem mem_cover_iff (u : List ι) (x : α) :
    x ∈ cover A u ↔ ∃ i ∈ u, x ∈ A i := by
  induction u with
  | nil => simp [cover]
  | cons i u ih =>
    rw [cover, mem_union, ih]
    simp

/-- The set represented by all tiles is independent of their permutation. -/
theorem cover_tiles_perm (w : Fin n → List ι) (π : Order n) :
    cover A (tiles w π).flatten = univ.biUnion (fun h ↦ cover A (w h)) := by
  rw [← cover_tiles]
  ext x
  simp only [mem_cover_iff (cover A), tiles, List.mem_ofFn, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨u, ⟨h, rfl⟩, hx⟩
    exact ⟨π h, hx⟩
  · rintro ⟨j, hj⟩
    exact ⟨w j, ⟨π.symm j, by rw [π.apply_symm_apply]⟩, hj⟩

theorem cover_tiles_before (w : Fin n → List ι) (π : Order n) (j : Fin n) :
    cover A ((tiles w π).take j.val).flatten = (previous π j).biUnion (fun h ↦ cover A (w h)) := by
  rw [← cover_tiles]
  ext x
  simp only [mem_cover_iff (cover A), tiles, List.mem_take_iff_getElem, List.getElem_ofFn,
    previous, mem_biUnion, mem_image, mem_filter, mem_univ, true_and, List.length_ofFn,
    lt_min_iff]
  constructor
  · rintro ⟨u, ⟨k, hk, rfl⟩, hx⟩
    exact ⟨π ⟨k, hk.2⟩, ⟨⟨k, hk.2⟩, hk.1, rfl⟩, hx⟩
  · rintro ⟨i, ⟨k, hk, rfl⟩, hx⟩
    exact ⟨w (π k), ⟨k.val, ⟨hk, k.isLt⟩, rfl⟩, hx⟩

/-- Read a prefix sum at its explicit slots. -/
theorem scan_slots (F : Finset α → ι → ℝ) (P : Finset α) (w : Fin n → ι) :
    scan A F P (List.ofFn w) =
      ∑ h, F (P ∪ cover A ((List.ofFn w).take h.val)) (w h) := by
  induction n generalizing P with
  | zero => simp [scan]
  | succ n ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, scan, ih]
    simp only [Fin.val_zero, List.take_zero, cover, union_empty, Fin.val_succ,
      List.take_succ_cons, union_assoc]

/-! ## Insertions within one group -/

/-- In the single rectangle, `a` and `b` are other moving tiles on the left
and right, written out as atom lists. The inserted opposite list is `v`. -/
def slotOrder (a b v : List ι) (w : Fin n → List ι) (π : Order n) (k : Fin (n + 1)) : List ι :=
  a ++ ((tiles w π).take k.val).flatten ++ v ++ ((tiles w π).drop k.val).flatten ++ b

def slotSlack (f : Finset α → ℝ) (X P : Finset α) (a b v : List ι)
    (w : Fin n → List ι) (π : Order n) (k : Fin (n + 1)) : ℝ :=
  localSlack A f X P (slotOrder a b v w π k)

theorem slot_change (f : Finset α → ℝ) (X P : Finset α) (a b v : List ι)
    (w : Fin n → List ι) (π : Order n) (j : Fin n) :
    decrease (slotSlack A f X P a b v w π) j =
      tileJump A f X v (P ∪ cover A a ∪ cover A ((tiles w π).take j.val).flatten) (w (π j)) := by
  have hj : j.val < (tiles w π).length := by simp [tiles]
  have he : (tiles w π)[j.val] = w (π j) := by simp [tiles]
  have h := insertion_change A f X P v (a ++ ((tiles w π).take j.val).flatten) (w (π j))
    (((tiles w π).drop (j.val + 1)).flatten ++ b)
  rw [decrease, slotSlack, slotSlack, slotOrder, slotOrder, Fin.val_castSucc, Fin.val_succ,
    List.take_succ_eq_append_getElem hj, List.drop_eq_getElem_cons hj, he]
  simpa only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, cover_append, union_assoc] using h

/-- The required dependence is verified on the actual order slacks. No
unanimity of the atoms or sign condition on the jumps is used. -/
theorem slot_prefix (f : Finset α → ℝ) (X P : Finset α) (a b v : List ι)
    (w : Fin n → List ι) : PrefixDecreases (slotSlack A f X P a b v w) := by
  refine ⟨fun _ S i ↦ tileJump A f X v (P ∪ cover A a ∪ S.biUnion (fun k ↦ cover A (w k))) (w i),
    ?_⟩
  intro π j
  rw [slot_change, cover_tiles_before]

theorem slot_weighted (f : Finset α → ℝ) (X P : Finset α) (a b v : List ι)
    (w : Fin n → List ι) (π : Order n) (t : List ι → ℝ) :
    ∑ j, decrease (slotSlack A f X P a b v w π) j * t (w (π j)) =
      weighted A f X (P ∪ cover A a) v t (tiles w π) := by
  rw [weighted, tiles, scan_slots]
  refine sum_congr rfl ?_
  intro j _
  rw [slot_change, cover_tiles, mul_comm]
  rfl

theorem slot_nonneg {f : Finset α → ℝ} (hf : IsSubmodular f) (X P : Finset α)
    {a b v : List ι} {w : Fin n → List ι} {π : Order n}
    (hv : v.Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hw : (a ++ (tiles w π).flatten ++ b).Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hd : Disjoint (cover A (a ++ (tiles w π).flatten ++ b)) (cover A v)) (k : Fin (n + 1)) :
    0 ≤ slotSlack A f X P a b v w π k := by
  let u := (tiles w π).take k.val
  let z := (tiles w π).drop k.val
  have he : ([a] ++ u) ++ (z ++ [b]) = [a] ++ tiles w π ++ [b] := by
    simp [u, z, ← List.append_assoc ((tiles w π).take k.val)]
  have hr : ([a] ++ tiles w π ++ [b]).flatten = a ++ (tiles w π).flatten ++ b := by simp
  have h := insertion_nonneg A hf X P hv (hr.symm ▸ hw) (hr.symm ▸ hd) _ _ he
  simpa [slotSlack, slotOrder, u, z, List.append_assoc] using h

theorem tile_variation {f : Finset α → ℝ} (hf : IsSubmodular f) (X P : Finset α)
    {ws : List (List ι)} {v : List ι} (hd : Disjoint (cover A ws.flatten) (cover A v)) :
    scan (cover A) (fun Q w ↦ |tileJump A f X v Q w|) P ws ≤
      mass f P (cover A ws.flatten) (cover A v) := by
  induction ws generalizing P with
  | nil => simp [scan, cover]
  | cons w ws ih =>
    rw [List.flatten_cons, cover_append, disjoint_union_left] at hd
    rw [scan, List.flatten_cons, cover_append, mass_union_left]
    exact add_le_add (abs_tileJump_le A hf X P hd.1) (ih _ hd.2)

/-- Even the full variation of one group's cuts is paid by the original
rectangle. The bound is independent of the order of the other groups. -/
theorem slot_variation {f : Finset α → ℝ} (hf : IsSubmodular f) (X P : Finset α)
    {a b v : List ι} {w : Fin n → List ι} {π : Order n}
    (hd : Disjoint (cover A (a ++ (tiles w π).flatten ++ b)) (cover A v)) :
    ∑ j, |decrease (slotSlack A f X P a b v w π) j| ≤
      mass f P (cover A (a ++ (tiles w π).flatten ++ b)) (cover A v) := by
  have hw : Disjoint (cover A (tiles w π).flatten) (cover A v) := by
    simp only [cover_append, disjoint_union_left] at hd
    exact hd.1.2
  have he : ([a] ++ tiles w π ++ [b]).flatten = a ++ (tiles w π).flatten ++ b := by simp
  have hinter := interval_mass_le A hf P (a := [a]) (u := tiles w π) (b := [b])
    (v := v) (by rw [he]; exact hd)
  rw [he, List.flatten_cons, List.flatten_nil, List.append_nil] at hinter
  refine le_trans ?_ ((tile_variation A hf X (P ∪ cover A a) hw).trans hinter)
  rw [tiles, scan_slots]
  refine le_of_eq (sum_congr rfl ?_)
  intro j _
  rw [slot_change, cover_tiles]
  rfl

/-- Both the tested statistic and all premises of the group inequality are
now expressed directly in terms of the moving tiles. -/
theorem tile_group_bound {Ω : Type*} (S : Finset Ω) (p : Ω → ℝ) (hp : ∀ o ∈ S, 0 ≤ p o)
    (f : Ω → Finset α → ℝ) (hf : ∀ o ∈ S, IsSubmodular (f o)) (X : Ω → Finset α)
    (P : Finset α) (a b v : List ι) (w : Fin (n + 1) → List ι)
    (t : Ω → List ι → ℝ) (L : Order (n + 1) → ℝ) {N : ℕ} (hn : n + 1 ≤ N)
    (hv : v.Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hw : ∀ π, (a ++ (tiles w π).flatten ++ b).Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hd : ∀ π, Disjoint (cover A (a ++ (tiles w π).flatten ++ b)) (cover A v))
    {K : ℝ} (hK : 0 < K) (hL : ∀ π, 0 ≤ L π)
    (ht : ∀ o ∈ S, ∑ i, t o (w i) ^ 2 ≤ K ^ 2) (hu : ∀ o ∈ S, ∀ i, |t o (w i)| ≤ 1)
    (hbudget : ∀ π j, ∑ o ∈ S, p o * slotSlack A (f o) (X o) P a b v w π j ≤ L π) :
    let U := cover A a ∪ univ.biUnion (fun i ↦ cover A (w i)) ∪ cover A b
    (∑ o ∈ S, p o * ∑ π, weighted A (f o) (X o) (P ∪ cover A a) v (t o) (tiles w π)) ≤
      threshold (orderFor N) K * (2 + 4 * ((Nat.clog 2 n : ℝ) + 1)) * (∑ π, L π) +
        (Fintype.card (Order (n + 1)) : ℝ) *
          (∑ o ∈ S, p o * mass (f o) P U (cover A v)) / (N : ℝ) ^ 90 := by
  dsimp only
  simp_rw [← slot_weighted A _ _ _ _ b]
  refine group_bound S p hp (fun o i ↦ t o (w i))
    (fun o ↦ slotSlack A (f o) (X o) P a b v w) _ L hn hK ?_ hL ht hu
    (fun o _ ↦ slot_prefix A _ _ _ _ _ _ _) ?_ ?_ hbudget
  · intro o ho
    apply mass_nonneg (hf o ho)
    have h := hd (Equiv.refl _)
    rwa [cover_append, cover_append, cover_tiles_perm] at h
  · exact fun o ho π ↦ slot_nonneg A (hf o ho) (X o) P hv (hw π) (hd π)
  · intro o ho π
    have h := slot_variation A (hf o ho) (X o) P (hd π)
    rw [cover_append, cover_append, cover_tiles_perm] at h
    exact h

/-! ## Resampling one group in the product law -/

section Joint

variable {γ Ω κ : Type*} [Fintype γ] [DecidableEq γ] (size : γ → ℕ)

/-- Independent uniform group orders. The group at `i` has `size i + 1`
tiles, so every group listed is nonempty. -/
abbrev Tape := (i : γ) → Order (size i + 1)

/-- Exchange one coordinate with an extra copy of its permutation. -/
def refresh (i : γ) : Equiv.Perm (Tape size × Order (size i + 1)) where
  toFun x := (Function.update x.1 i x.2, x.1 i)
  invFun x := (Function.update x.1 i x.2, x.1 i)
  left_inv x := by simp [Function.update_idem, Function.update_eq_self]
  right_inv x := by simp [Function.update_idem, Function.update_eq_self]

/-- Summing after refreshing one coordinate preserves the joint law. -/
theorem refresh_sum (i : γ) (F : Tape size → ℝ) :
    ∑ π : Tape size, ∑ σ, F (Function.update π i σ) =
      (Fintype.card (Order (size i + 1)) : ℝ) * ∑ π, F π := by
  have h := Equiv.sum_comp (refresh size i) (fun x ↦ F x.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [refresh, Equiv.coe_fn_mk, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  exact h

theorem refresh_bound (i : γ) (F L : Tape size → ℝ) (B e : ℝ)
    (h : ∀ π : Tape size, (∑ σ, F (Function.update π i σ)) ≤
      B * (∑ σ, L (Function.update π i σ)) + (Fintype.card (Order (size i + 1)) : ℝ) * e) :
    (∑ π, F π) ≤ B * (∑ π, L π) + (Fintype.card (Tape size) : ℝ) * e := by
  have ht := sum_le_sum (s := univ) fun π _ ↦ h π
  rw [refresh_sum, sum_add_distrib, ← mul_sum, refresh_sum, sum_const, card_univ,
    nsmul_eq_mul] at ht
  have hn : 0 < (Fintype.card (Order (size i + 1)) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hn
  linarith only [ht]

/-- The harmonic coefficient for one group, using the ambient bound `N`. -/
def groupFactor (N : ℕ) (K : ℝ) : ℝ :=
  threshold (orderFor N) K * (2 + 4 * ((Nat.clog 2 N : ℝ) + 1))

theorem groupFactor_nonneg (N : ℕ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ groupFactor N K :=
  mul_nonneg (threshold_nonneg _ hK) (by positivity)

/-- Posterior-weighted contribution of one specified group at a fixed tape. -/
def contribution (i : γ) (S : Finset Ω) (p : Ω → ℝ)
    (U : Ω → Fin (size i + 1) → ℝ) (D : Ω → Tape size → Fin (size i + 2) → ℝ)
    (π : Tape size) : ℝ :=
  ∑ o ∈ S, p o * ∑ j, decrease (D o π) j * U o (π i j)

theorem tape_group_bound (i : γ) (S : Finset Ω) (p : Ω → ℝ) (hp : ∀ o ∈ S, 0 ≤ p o)
    (U : Ω → Fin (size i + 1) → ℝ) (D : Ω → Tape size → Fin (size i + 2) → ℝ)
    (H : Ω → ℝ) (L : Tape size → ℝ) {N : ℕ} (hn : size i + 1 ≤ N)
    {K : ℝ} (hK : 0 < K) (hH : ∀ o ∈ S, 0 ≤ H o) (hL : ∀ π, 0 ≤ L π)
    (hU : ∀ o ∈ S, ∑ j, U o j ^ 2 ≤ K ^ 2) (hu : ∀ o ∈ S, ∀ j, |U o j| ≤ 1)
    (had : ∀ o ∈ S, ∀ π, PrefixDecreases (fun σ ↦ D o (Function.update π i σ)))
    (hD : ∀ o ∈ S, ∀ π j, 0 ≤ D o π j)
    (hv : ∀ o ∈ S, ∀ π, ∑ j, |decrease (D o π) j| ≤ H o)
    (hbudget : ∀ π j, ∑ o ∈ S, p o * D o π j ≤ L π) :
    (∑ π, contribution size i S p U D π) ≤ groupFactor N K * (∑ π, L π) +
      (Fintype.card (Tape size) : ℝ) * ((∑ o ∈ S, p o * H o) / (N : ℝ) ^ 90) := by
  apply refresh_bound size i
  intro π
  have ht := group_bound S p hp U (fun o σ ↦ D o (Function.update π i σ)) H
    (fun σ ↦ L (Function.update π i σ)) hn hK hH (fun _ ↦ hL _) hU hu
    (fun o ho ↦ had o ho π) (fun o ho σ ↦ hD o ho _) (fun o ho σ ↦ hv o ho _)
    (fun _ ↦ hbudget _)
  simp only [contribution, Function.update_self]
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine le_trans ht ?_
  rw [mul_div_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ hL _)) le_rfl
  apply mul_le_mul_of_nonneg_left _ (threshold_nonneg _ hK.le)
  have hc : (Nat.clog 2 (size i) : ℝ) ≤ Nat.clog 2 N := by
    exact_mod_cast Nat.clog_mono_right 2 (Nat.le_of_succ_le hn)
  linarith only [hc]

variable [DecidableEq κ]

omit [DecidableEq γ] in
/-- A common window charge can be used once for each group assigned to the
window. Only the largest multiplicity matters. -/
theorem sum_by_window (I : Finset κ) (window : γ → κ) (hw : ∀ i, window i ∈ I)
    {G : ℝ} (hg : ∀ k ∈ I, ((univ.filter fun i ↦ window i = k).card : ℝ) ≤ G)
    (x : κ → ℝ) (hx : ∀ k ∈ I, 0 ≤ x k) :
    ∑ i, x (window i) ≤ G * ∑ k ∈ I, x k := by
  rw [← sum_fiberwise_of_maps_to (g := window) (t := I) (fun i _ ↦ hw i), mul_sum]
  refine sum_le_sum ?_
  intro k hk
  calc
    _ = ∑ _i ∈ univ.filter (fun i ↦ window i = k), x k :=
      sum_congr rfl fun _ hi ↦ by rw [(mem_filter.mp hi).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hg k hk) (hx k hk)

omit [DecidableEq γ] in
theorem total_variation_charge (S : Finset Ω) (p : Ω → ℝ) (hp : ∀ o ∈ S, 0 ≤ p o)
    (I : Finset κ) (window : γ → κ) (hw : ∀ i, window i ∈ I)
    {N : ℕ} (hN : 0 < N) (hn : ∀ k ∈ I, (univ.filter fun i ↦ window i = k).card ≤ N)
    (H : κ → Ω → ℝ) (hH : ∀ k ∈ I, ∀ o ∈ S, 0 ≤ H k o) :
    (∑ i, (∑ o ∈ S, p o * H (window i) o) / (N : ℝ) ^ 90) ≤
      (∑ o ∈ S, p o * ∑ k ∈ I, H k o) / (N : ℝ) ^ 89 := by
  have ht := sum_by_window I window hw (G := (N : ℝ)) (fun k hk ↦ by exact_mod_cast hn k hk)
    (fun k ↦ ∑ o ∈ S, p o * H k o)
    (fun k hk ↦ sum_nonneg fun o ho ↦ mul_nonneg (hp o ho) (hH k hk o ho))
  rw [sum_comm (s := I)] at ht
  simp_rw [← mul_sum] at ht
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hN
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ht (by positivity)) (le_of_eq ?_)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, pow_succ' (N : ℝ) 89, mul_div_mul_left _ _ hn'.ne']

/-- Combine all groups in a single orientation. The order tape is sampled
once. Its cuts may have different budgets `L k π` in different windows.
The bound is independent of the number of windows. The coefficient `G`
bounds the number of groups per window. -/
theorem joint_bound (S : Finset Ω) (p : Ω → ℝ) (hp : ∀ o ∈ S, 0 ≤ p o)
    (I : Finset κ) (window : γ → κ) (hw : ∀ i, window i ∈ I)
    (U : (i : γ) → Ω → Fin (size i + 1) → ℝ)
    (D : (i : γ) → Ω → Tape size → Fin (size i + 2) → ℝ)
    (H : κ → Ω → ℝ) (L : κ → Tape size → ℝ) {N : ℕ}
    (hN : 0 < N) (hn : ∀ i, size i + 1 ≤ N)
    {G K Λ : ℝ} (hG : 0 ≤ G) (hK : 0 < K)
    (hg : ∀ k ∈ I, ((univ.filter fun i ↦ window i = k).card : ℝ) ≤ G)
    (hg' : ∀ k ∈ I, (univ.filter fun i ↦ window i = k).card ≤ N)
    (hH : ∀ k ∈ I, ∀ o ∈ S, 0 ≤ H k o) (hL : ∀ k ∈ I, ∀ π, 0 ≤ L k π)
    (hU : ∀ i, ∀ o ∈ S, ∑ j, U i o j ^ 2 ≤ K ^ 2)
    (hu : ∀ i, ∀ o ∈ S, ∀ j, |U i o j| ≤ 1)
    (had : ∀ i, ∀ o ∈ S, ∀ π, PrefixDecreases (fun σ ↦ D i o (Function.update π i σ)))
    (hD : ∀ i, ∀ o ∈ S, ∀ π j, 0 ≤ D i o π j)
    (hv : ∀ i, ∀ o ∈ S, ∀ π, ∑ j, |decrease (D i o π) j| ≤ H (window i) o)
    (hcut : ∀ i π j, ∑ o ∈ S, p o * D i o π j ≤ L (window i) π)
    (hbudget : ∀ π, ∑ k ∈ I, L k π ≤ Λ) :
    (∑ π, ∑ i, contribution size i S p (U i) (D i) π) ≤
      (Fintype.card (Tape size) : ℝ) *
        (groupFactor N K * (G * Λ) + (∑ o ∈ S, p o * ∑ k ∈ I, H k o) / (N : ℝ) ^ 89) := by
  have hreg : (∑ i, ∑ π, L (window i) π) ≤ (Fintype.card (Tape size) : ℝ) * (G * Λ) := by
    rw [sum_comm]
    have h := sum_le_card_nsmul univ (fun π ↦ ∑ i, L (window i) π) (G * Λ) (by
      intro π _
      exact (sum_by_window I window hw hg (fun k ↦ L k π) (fun k hk ↦ hL k hk π)).trans
        (mul_le_mul_of_nonneg_left (hbudget π) hG))
    simpa only [card_univ, nsmul_eq_mul] using h
  have ht := sum_le_sum (s := univ) fun i _ ↦ tape_group_bound size i S p hp (U i) (D i)
    (H (window i)) (L (window i)) (hn i) hK (hH _ (hw i)) (hL _ (hw i))
    (hU i) (hu i) (had i) (hD i) (hv i) (hcut i)
  rw [sum_comm]
  refine le_trans ht ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, mul_add]
  refine add_le_add ?_ ?_
  · rw [mul_left_comm (Fintype.card (Tape size) : ℝ)]
    exact mul_le_mul_of_nonneg_left hreg (groupFactor_nonneg _ hK.le)
  · exact mul_le_mul_of_nonneg_left (total_variation_charge S p hp I window hw hN hg' H hH)
      (Nat.cast_nonneg _)

end Joint

/-! ## From individual cuts to the whole rectangle -/

/-- Maximize the posterior mean separately in each window after fixing the
tape. The maximizing tuple is a deterministic choice under that tape. -/
theorem maximize_budget {κ C T : Type*} (I : Finset κ) (cuts : κ → Finset C)
    (hne : ∀ k, (cuts k).Nonempty) (cost : κ → T → C → ℝ)
    (hn : ∀ k ∈ I, ∀ π c, c ∈ cuts k → 0 ≤ cost k π c)
    {Λ : ℝ} (h : ∀ π, ∀ c : κ → C, (∀ k ∈ I, c k ∈ cuts k) →
      ∑ k ∈ I, cost k π (c k) ≤ Λ) :
    ∃ L : κ → T → ℝ, (∀ k ∈ I, ∀ π, 0 ≤ L k π) ∧
      (∀ k ∈ I, ∀ π c, c ∈ cuts k → cost k π c ≤ L k π) ∧
      (∀ π, ∑ k ∈ I, L k π ≤ Λ) := by
  choose best hmem hbest using fun k π ↦ exists_max_image (cuts k) (cost k π) (hne k)
  exact ⟨fun k π ↦ cost k π (best k π), fun k hk π ↦ hn k hk π _ (hmem k π),
    fun k _ π ↦ hbest k π, fun π ↦ h π (fun k ↦ best k π) (fun k _ ↦ hmem k π)⟩

theorem scale_prefix {D : Order n → Fin (n + 1) → ℝ} (h : PrefixDecreases D) (q : ℝ) :
    PrefixDecreases (fun π j ↦ q * D π j) := by
  obtain ⟨F, hF⟩ := h
  refine ⟨fun j S i ↦ q * F j S i, fun π j ↦ ?_⟩
  rw [decrease, ← mul_sub]
  exact congrArg (q * ·) (hF π j)

theorem scale_variation {D : Fin (n + 1) → ℝ} {q H : ℝ} (hq : 0 ≤ q)
    (h : ∑ j, |decrease D j| ≤ H) :
    ∑ j, |decrease (fun j ↦ q * D j) j| ≤ q * H := by
  simp only [decrease, ← mul_sub, abs_mul, abs_of_nonneg hq, ← mul_sum]
  exact mul_le_mul_of_nonneg_left h hq

section Groups

variable {γ : Type*} [DecidableEq γ] (size : γ → ℕ)
  (w : (i : γ) → Fin (size i + 1) → List ι)

/-- Expand a list of groups to the list of their permuted tiles. -/
def schedule (π : Tape size) (l : List γ) : List (List ι) :=
  l.flatMap fun i ↦ tiles (w i) (π i)

/-- Matching a group's cuts to the actual full insertion order, including
the common factor `q` for activation and normalization. -/
def Fits (f : Finset α → ℝ) (X P : Finset α) (a b v : List ι) (q : ℝ)
    (π : Tape size) (l : List γ) (D : (i : γ) → Fin (size i + 2) → ℝ) : Prop :=
  ∀ i u r, l = u ++ i :: r → ∀ j, D i j = q * slotSlack A f X P
    (a ++ (schedule size w π u).flatten) ((schedule size w π r).flatten ++ b) v (w i) (π i) j

theorem scheduled_weighted (f : Finset α → ℝ) (X P : Finset α) (a b v : List ι)
    (q : ℝ) (π : Tape size) {l : List γ} (hl : l.Nodup)
    (D : (i : γ) → Fin (size i + 2) → ℝ)
    (hD : Fits A size w f X P a b v q π l D) (t : List ι → ℝ) :
    (∑ i ∈ l.toFinset, ∑ j, decrease (D i) j * t (w i (π i j))) =
      q * weighted A f X (P ∪ cover A a) v t (schedule size w π l) := by
  induction l generalizing a with
  | nil => simp [schedule, weighted, scan]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hh : ∀ j, D i j =
        q * slotSlack A f X P a ((schedule size w π l).flatten ++ b) v (w i) (π i) j := by
      simpa [schedule] using hD i [] l rfl
    have ht : Fits A size w f X P (a ++ (tiles (w i) (π i)).flatten) b v q π l D := by
      intro k u r he j
      have h := hD k (i :: u) r (by rw [List.cons_append, he]) j
      simpa only [schedule, List.flatMap_cons, List.flatten_append, List.append_assoc] using h
    have hs : schedule size w π (i :: l) = tiles (w i) (π i) ++ schedule size w π l := rfl
    rw [List.toFinset_cons, sum_insert (by simpa using hi), ih _ hl ht, hs,
      weighted_append, mul_add, cover_append, union_assoc]
    congr 1
    rw [← slot_weighted A f X P a ((schedule size w π l).flatten ++ b), mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [decrease, hh, hh, ← mul_sub, mul_assoc, decrease]

/-- For a single orientation, the sum tested in `joint_bound` is precisely
the mass-weighted mean of the actual sampled statistic. -/
theorem scheduled_sample [DecidableEq ι] {f : Finset α → ℝ} (hf : IsSubmodular f)
    (X P : Finset α) (v : List ι) (q : ℝ) (π : Tape size) {l : List γ} (hl : l.Nodup)
    (D : (i : γ) → Fin (size i + 2) → ℝ)
    (hD : Fits A size w f X P [] [] v q π l D) {t : List ι → ℝ} {z : ι → ℝ}
    (hz : ∀ a ∈ schedule size w π l, ∀ i ∈ a, z i = t a)
    (hu : (schedule size w π l).flatten.Nodup) (hv : v.Nodup)
    (hd : Disjoint (cover A (schedule size w π l).flatten) (cover A v)) :
    let u := (schedule size w π l).flatten
    (∑ i ∈ l.toFinset, ∑ j, decrease (D i) j * t (w i (π i j))) =
      q * mass f P (cover A u) (cover A v) *
        SampleGrid.Program.mean f (Pressure.score A f X P u v (fun i _ ↦ z i))
          (SampleGrid.sample A P u v) := by
  dsimp only
  rw [scheduled_weighted A size w f X P [] [] v q π hl D hD t, cover, union_empty,
    mul_assoc, Pressure.one_sided_cell A hf X P hu hv hd hz]


theorem schedule_unchanged {l : List γ} {i : γ} (hi : i ∉ l)
    (π : Tape size) (σ : Order (size i + 1)) :
    schedule size w (Function.update π i σ) l = schedule size w π l := by
  refine List.flatMap_congr ?_
  intro k hk
  have hki : k ≠ i := by rintro rfl; exact hi hk
  rw [Function.update_of_ne hki]

omit [DecidableEq γ] in
theorem schedule_split (π : Tape size) (u r : List γ) (i : γ) :
    (schedule size w π (u ++ i :: r)).flatten =
      (schedule size w π u).flatten ++ (tiles (w i) (π i)).flatten ++
        (schedule size w π r).flatten := by
  simp only [schedule, List.flatMap_append, List.flatMap_cons, List.flatten_append,
    List.append_assoc]

/-- When group `i` is resampled, the orders in its two surrounding lists
stay fixed. This verifies the permutation hypothesis with real prefixes. -/
theorem fits_prefix {f : Finset α → ℝ} {X P : Finset α} {v : List ι} {q : ℝ}
    {l : List γ} (hl : l.Nodup) {i : γ} (hi : i ∈ l)
    (D : (k : γ) → Tape size → Fin (size k + 2) → ℝ)
    (hD : ∀ π, Fits A size w f X P [] [] v q π l (fun k ↦ D k π)) (π : Tape size) :
    PrefixDecreases (fun σ ↦ D i (Function.update π i σ)) := by
  obtain ⟨u, r, he⟩ := List.append_of_mem hi
  rw [he, List.nodup_append] at hl
  have hu : i ∉ u := fun h ↦ hl.2.2 i h i List.mem_cons_self rfl
  have hr := (List.nodup_cons.mp hl.2.1).1
  have hs : (fun σ ↦ D i (Function.update π i σ)) =
      (fun σ j ↦ q * slotSlack A f X P (schedule size w π u).flatten
        (schedule size w π r).flatten v (w i) σ j) := by
    funext σ j
    have ht := hD (Function.update π i σ) i u r he j
    simpa only [schedule_unchanged size w hu, schedule_unchanged size w hr,
      Function.update_self, List.nil_append, List.append_nil] using ht
  rw [hs]
  exact scale_prefix (slot_prefix A f X P _ _ _ _) q

omit [DecidableEq γ] in
theorem fits_bounds {f : Finset α → ℝ} (hf : IsSubmodular f) {X P : Finset α}
    {v : List ι} {q : ℝ} (hq : 0 ≤ q) {l : List γ} {π : Tape size} {i : γ} (hi : i ∈ l)
    {D : (k : γ) → Fin (size k + 2) → ℝ}
    (hD : Fits A size w f X P [] [] v q π l D)
    (hv : v.Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hw : (schedule size w π l).flatten.Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hd : Disjoint (cover A (schedule size w π l).flatten) (cover A v)) :
    (∀ j, 0 ≤ D i j) ∧
    (∑ j, |decrease (D i) j|) ≤ q * mass f P (cover A (schedule size w π l).flatten) (cover A v) := by
  obtain ⟨u, r, he⟩ := List.append_of_mem hi
  have hstep := funext (hD i u r he)
  simp only [List.nil_append, List.append_nil] at hstep
  rw [he, schedule_split] at hw hd
  rw [hstep, he, schedule_split]
  exact ⟨fun j ↦ mul_nonneg hq (slot_nonneg A hf X P hv hw hd j),
    scale_variation hq (slot_variation A hf X P hd)⟩

end Groups

section Windows

variable {γ Ω κ : Type*} [Fintype γ] [DecidableEq γ] [DecidableEq κ]
  (size : γ → ℕ) (w : (i : γ) → Fin (size i + 1) → List ι)

/-- Window membership agrees with the prescribed list of groups. -/
def ListsGroups (I : Finset κ) (window : γ → κ) (groups : κ → List γ) : Prop :=
  (∀ i, window i ∈ I) ∧ ∀ k ∈ I, (groups k).Nodup ∧ ∀ i, i ∈ groups k ↔ window i = k

theorem grouped_sum (I : Finset κ) (window : γ → κ) (groups : κ → List γ)
    (hl : ListsGroups I window groups)
    (f : Finset α → ℝ) (X : Finset α) (P : κ → Finset α) (v : κ → List ι)
    (q : κ → ℝ) (t : κ → List ι → ℝ) (π : Tape size) (D : (i : γ) → Fin (size i + 2) → ℝ)
    (hD : ∀ k ∈ I, Fits A size w f X (P k) [] [] (v k) (q k) π (groups k) D) :
    (∑ i, ∑ j, decrease (D i) j * t (window i) (w i (π i j))) =
      ∑ k ∈ I, q k * weighted A f X (P k) (v k) (t k) (schedule size w π (groups k)) := by
  rw [← sum_fiberwise_of_maps_to (t := I) (g := window) (fun i _ ↦ hl.1 i)]
  refine sum_congr rfl ?_
  intro k hk
  obtain ⟨hnd, hg⟩ := hl.2 k hk
  have he : univ.filter (fun i ↦ window i = k) = (groups k).toFinset := by
    ext i
    simp [hg]
  rw [he]
  have h := scheduled_weighted A size w f X (P k) [] [] (v k) (q k) π hnd D (hD k hk) (t k)
  rw [cover, union_empty] at h
  rw [← h]
  exact sum_congr rfl fun i hi ↦ by rw [(hg i).mp (List.mem_toFinset.mp hi)]

/-- An upper bound for the full grid statistic in one orientation. The
opposite orders `v` are fixed here and may be averaged afterwards. The
scaling `q` may depend on both window and input. In applications `H` is
the scaled rectangle mass and `L` is the maximum expected slack at a cut. -/
theorem scheduled_joint_bound (S : Finset Ω) (p : Ω → ℝ) (hp : ∀ o ∈ S, 0 ≤ p o)
    (f : Ω → Finset α → ℝ) (hf : ∀ o ∈ S, IsSubmodular (f o)) (X : Ω → Finset α)
    (I : Finset κ) (window : γ → κ) (groups : κ → List γ) (hl : ListsGroups I window groups)
    (P : κ → Finset α) (v : κ → List ι) (q : κ → Ω → ℝ) (hq : ∀ k ∈ I, ∀ o ∈ S, 0 ≤ q k o)
    (t : κ → Ω → List ι → ℝ) (H : κ → Ω → ℝ) (L : κ → Tape size → ℝ)
    (D : (i : γ) → Ω → Tape size → Fin (size i + 2) → ℝ)
    (hfit : ∀ k ∈ I, ∀ o ∈ S, ∀ π, Fits A size w (f o) (X o) (P k) [] [] (v k) (q k o)
      π (groups k) (fun i ↦ D i o π))
    (hv : ∀ k ∈ I, (v k).Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hu : ∀ k ∈ I, ∀ π, (schedule size w π (groups k)).flatten.Pairwise
      (fun i j ↦ Disjoint (A i) (A j)))
    (hd : ∀ k ∈ I, ∀ π, Disjoint (cover A (schedule size w π (groups k)).flatten) (cover A (v k)))
    (hH : ∀ k ∈ I, ∀ o ∈ S, ∀ π, H k o = q k o *
      mass (f o) (P k) (cover A (schedule size w π (groups k)).flatten) (cover A (v k)))
    {N : ℕ} (hN : 0 < N) (hn : ∀ i, size i + 1 ≤ N) {G K Λ : ℝ} (hG : 0 ≤ G) (hK : 0 < K)
    (hg : ∀ k ∈ I, ((groups k).length : ℝ) ≤ G) (hg' : ∀ k ∈ I, (groups k).length ≤ N)
    (ht : ∀ i, ∀ o ∈ S, ∑ j, t (window i) o (w i j) ^ 2 ≤ K ^ 2)
    (ht' : ∀ i, ∀ o ∈ S, ∀ j, |t (window i) o (w i j)| ≤ 1)
    (hL : ∀ k ∈ I, ∀ π, 0 ≤ L k π)
    (hcut : ∀ i π j, ∑ o ∈ S, p o * D i o π j ≤ L (window i) π)
    (hbudget : ∀ π, ∑ k ∈ I, L k π ≤ Λ) :
    (∑ π : Tape size, ∑ o ∈ S, p o * ∑ k ∈ I, q k o *
      weighted A (f o) (X o) (P k) (v k) (t k o) (schedule size w π (groups k))) ≤
      (Fintype.card (Tape size) : ℝ) *
        (groupFactor N K * (G * Λ) + (∑ o ∈ S, p o * ∑ k ∈ I, H k o) / (N : ℝ) ^ 89) := by
  have hmem (i : γ) : i ∈ groups (window i) := ((hl.2 _ (hl.1 i)).2 i).mpr rfl
  have hcard (k : κ) (hk : k ∈ I) :
      (univ.filter fun i ↦ window i = k).card = (groups k).length := by
    have he : (univ.filter fun i ↦ window i = k) = (groups k).toFinset := by
      ext i
      simp [(hl.2 k hk).2]
    rw [he, List.toFinset_card_of_nodup (hl.2 k hk).1]
  have hpos (k : κ) (hk : k ∈ I) (o : Ω) (ho : o ∈ S) : 0 ≤ H k o := by
    let π : Tape size := fun _ ↦ Equiv.refl _
    rw [hH k hk o ho π]
    exact mul_nonneg (hq k hk o ho) (mass_nonneg (hf o ho) _ (hd k hk π))
  have hb (i : γ) (o : Ω) (ho : o ∈ S) (π : Tape size) :
      (∀ j, 0 ≤ D i o π j) ∧ ∑ j, |decrease (D i o π) j| ≤ H (window i) o := by
    have hk := hl.1 i
    rw [hH _ hk o ho π]
    exact fits_bounds A size w (hf o ho) (hq _ hk o ho) (hmem i)
      (hfit _ hk o ho π) (hv _ hk) (hu _ hk π) (hd _ hk π)
  let U := fun i o j ↦ t (window i) o (w i j)
  have htape := joint_bound size S p hp I window hl.1 U D H L hN hn hG hK
    (fun k hk ↦ by rw [hcard k hk]; exact hg k hk)
    (fun k hk ↦ by rw [hcard k hk]; exact hg' k hk) hpos hL ht ht'
    (fun i o ho ↦ fits_prefix A size w (hl.2 _ (hl.1 i)).1 (hmem i) (fun k ↦ D k o)
      (hfit _ (hl.1 i) o ho))
    (fun i o ho π ↦ (hb i o ho π).1) (fun i o ho π ↦ (hb i o ho π).2) hcut hbudget
  refine le_trans (le_of_eq ?_) htape
  refine sum_congr rfl ?_
  intro π _
  unfold contribution
  rw [sum_comm (s := univ (α := γ)) (t := S)]
  refine sum_congr rfl ?_
  intro o ho
  rw [← mul_sum, ← grouped_sum A size w I window groups hl (f o) (X o) P v
    (fun k ↦ q k o) (fun k ↦ t k o) π (fun i ↦ D i o π) (fun k hk ↦ hfit k hk o ho π)]

end Windows

/-! ## Removing the mass weight from the sampled statistic -/

open SampleGrid Pressure

/-- A uniform bound on the statistic is needed only inside its own lists.
This follows from the exact output law, including a zero-mass grid. -/
theorem score_bound [DecidableEq ι] {f : Finset α → ℝ} (hf : IsSubmodular f)
    (X P : Finset α) {u v : List ι} (hu : u.Nodup) (hv : v.Nodup)
    (hd : Disjoint (cover A u) (cover A v)) (K : ι → ι → ℝ)
    (hK : ∀ i ∈ u, ∀ j ∈ v, |K i j| ≤ 2) :
    |Program.mean f (score A f X P u v K) (sample A P u v)| ≤ 2 := by
  rcases (mass_nonneg hf P hd).eq_or_lt with hz | hm
  · rw [sample_law A _ hf P hd, ← hz, ite_eq_right (lt_irrefl _), score, abs_zero]
    norm_num
  have hpt (Q : Finset α) (i : ι) (hi : i ∈ u) (j : ι) (hj : j ∈ v) :
      |jumpNum A f X Q i j * K i j| ≤ cell A f Q i j * 2 := by
    rw [abs_mul]
    exact mul_le_mul
      (abs_jumpNum_le A hf X Q (hd.mono (atom_subset_cover A hi) (atom_subset_cover A hj)))
      (hK i hi j hj) (abs_nonneg _) (cell_nonneg A hf hd Q hi hj)
  apply le_of_mul_le_mul_left _ hm
  rw [← abs_of_pos hm, ← abs_mul, sampled_grid A hf X P hu hv hd K, abs_of_pos hm,
    ← grid_mass, ← grid_mul, abs_le, neg_le, ← grid_neg]
  exact ⟨grid_mono A P (fun Q i hi j hj ↦ (neg_le_abs _).trans (hpt Q i hi j hj)),
    grid_mono A P (fun Q i hi j hj ↦ (le_abs_self _).trans (hpt Q i hi j hj))⟩

theorem average_abs {Ω : Type*} (S : Finset Ω) {p Z : Ω → ℝ} {B : ℝ}
    (hp : ∀ o ∈ S, 0 ≤ p o) (hp1 : ∑ o ∈ S, p o = 1) (hz : ∀ o ∈ S, |Z o| ≤ B) :
    |∑ o ∈ S, p o * Z o| ≤ B := by
  calc
    _ ≤ ∑ o ∈ S, |p o * Z o| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ o ∈ S, p o * B := by
      refine sum_le_sum ?_
      intro o ho
      rw [abs_mul, abs_of_nonneg (hp o ho)]
      exact mul_le_mul_of_nonneg_left (hz o ho) (hp o ho)
    _ = _ := by rw [← sum_mul, hp1, one_mul]

/-- The oscillation is measured before selecting a window. There is no
positive lower bound on its mass in this comparison. -/
theorem mass_proxy {Ω : Type*} (S : Finset Ω) {p m Z : Ω → ℝ} {ε : ℝ}
    (hp : ∀ o ∈ S, 0 ≤ p o) (hp1 : ∑ o ∈ S, p o = 1)
    (hosc : ∀ o ∈ S, ∀ u ∈ S, |m u - m o| ≤ ε) (hz : ∀ o ∈ S, |Z o| ≤ 2) :
    (∑ o ∈ S, p o * m o) * (∑ o ∈ S, p o * Z o) ≤
      (∑ o ∈ S, p o * (m o * Z o)) + 2 * ε := by
  let M := ∑ o ∈ S, p o * m o
  have hM (o : Ω) (ho : o ∈ S) : |M - m o| ≤ ε := by
    have h := average_abs S hp hp1 (Z := fun u ↦ m u - m o) (hosc o ho)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul] at h
    exact h
  have ht (o : Ω) (ho : o ∈ S) : |(M - m o) * Z o| ≤ 2 * ε := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hz _ ho) (hM _ ho) (abs_nonneg _) (by norm_num)
  have h := (le_abs_self _).trans (average_abs S hp hp1 ht)
  rw [← sub_le_iff_le_add']
  simp only [sub_mul, mul_sub, sum_sub_distrib] at h
  simp_rw [mul_left_comm _ M, ← mul_sum] at h
  exact h

/-- Uniform weights on the two independent tapes. The two orientation
inequalities may first hold the other side's order fixed. They are then
combined on the common sampled statistic, with one proxy error. -/
theorem combine_orientations {Ω T U : Type*} [Fintype T] [Fintype U]
    (S : Finset Ω) {p m : Ω → ℝ} {ε : ℝ}
    (hp : ∀ o ∈ S, 0 ≤ p o) (hp1 : ∑ o ∈ S, p o = 1)
    (hosc : ∀ o ∈ S, ∀ u ∈ S, |m u - m o| ≤ ε)
    (A B Z : T → U → Ω → ℝ) (hz : ∀ t u, ∀ o ∈ S, |Z t u o| ≤ 2)
    (hid : ∀ t u, ∀ o ∈ S, m o * Z t u o = A t u o + B t u o)
    {L R : ℝ}
    (hl : ∀ u, ∑ t, ∑ o ∈ S, p o * A t u o ≤ (Fintype.card T : ℝ) * L)
    (hr : ∀ t, ∑ u, ∑ o ∈ S, p o * B t u o ≤ (Fintype.card U : ℝ) * R) :
    (∑ o ∈ S, p o * m o) * (∑ t, ∑ u, ∑ o ∈ S, p o * Z t u o) ≤
      (Fintype.card T : ℝ) * Fintype.card U * (L + R + 2 * ε) := by
  have hpoint (t : T) (u : U) :
      (∑ o ∈ S, p o * m o) * (∑ o ∈ S, p o * Z t u o) ≤
        (∑ o ∈ S, p o * A t u o) + (∑ o ∈ S, p o * B t u o) + 2 * ε := by
    refine le_trans (mass_proxy S hp hp1 hosc (hz t u)) ?_
    rw [← sum_add_distrib]
    exact add_le_add (sum_le_sum fun o ho ↦ le_of_eq (by rw [hid t u o ho, mul_add])) le_rfl
  have htotal := sum_le_sum (s := univ) fun t _ ↦ sum_le_sum (s := univ) fun u _ ↦ hpoint t u
  simp only [← mul_sum] at htotal
  refine le_trans htotal ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hleft := sum_le_sum (s := univ) (fun u _ ↦ hl u)
  have hright := sum_le_sum (s := univ) (fun t _ ↦ hr t)
  rw [sum_comm, sum_const, card_univ, nsmul_eq_mul] at hleft
  rw [sum_const, card_univ, nsmul_eq_mul] at hright
  linarith only [hleft, hright]

end SFM.PermutationClock

end

