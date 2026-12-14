module

public import SFM.Core
public import Mathlib.Data.Nat.Log

/-!
# A sparse graph covering all crossing matchings

Edges are stored as pairs in a list. Orientations are immaterial for cut
counts, and list length counts every insertion, including repeated pairs.
For each finite insertion history a backward induction charges at most
four times the sum of the binary logarithms of the initial part sizes.
-/

@[expose] public section

namespace SFM.Crossing

open Finset

variable {α : Type*}

/-- Sum over edge occurrences, with multiplicity. -/
def edgeSum (w : α → α → ℕ) : List (α × α) → ℕ
  | [] => 0
  | (i,j) :: H => w i j + edgeSum w H

theorem edgeSum_append (w : α → α → ℕ) (H K : List (α × α)) :
    edgeSum w (H ++ K) = edgeSum w H + edgeSum w K := by
  induction H with
  | nil => simp [edgeSum]
  | cons e H ih => simp [edgeSum, ih, Nat.add_assoc]

/-- Edges separated by a binary cut. -/
def crossing (c : α → Bool) (H : List (α × α)) : ℕ :=
  edgeSum (fun i j => if c i = c j then 0 else 1) H

theorem crossing_append (c : α → Bool) (H K : List (α × α)) :
    crossing c (H ++ K) = crossing c H + crossing c K := edgeSum_append _ H K

/-- All occurrences are in the specified relation. -/
def Uses (G : α → α → Prop) (H : List (α × α)) : Prop :=
  ∀ i j, (i,j) ∈ H → G i j

variable [DecidableEq α] {V U : Finset α} {H M : List (α × α)}

/-- No vertex occurs twice, even in opposite roles. -/
inductive Matching : Finset α → List (α × α) → Prop where
  | nil (V : Finset α) : Matching V []
  | pair {V : Finset α} {i j : α} {M : List (α × α)}
    (hi : i ∈ V) (hj : j ∈ V) (hne : i ≠ j)
    (tail : Matching ((V.erase i).erase j) M) : Matching V ((i,j) :: M)

theorem Matching.mono (h : Matching V M) (hVU : V ⊆ U) : Matching U M := by
  induction h generalizing U with
  | nil => exact .nil _
  | @pair V i j M hi hj hne _ ih =>
    exact .pair (hVU hi) (hVU hj) hne
      (ih (erase_subset_erase j (erase_subset_erase i hVU)))

theorem Matching.ends (h : Matching V M) {i j : α} (he : (i,j) ∈ M) :
    i ∈ V ∧ j ∈ V ∧ i ≠ j := by
  induction h with
  | nil => simp at he
  | @pair V k l M hk hl hne _ ih =>
    rcases List.mem_cons.mp he with he | he
    · cases he
      exact ⟨hk, hl, hne⟩
    · obtain ⟨hi, hj, hne'⟩ := ih he
      have hsub := (erase_subset l (V.erase k)).trans (erase_subset k V)
      exact ⟨hsub hi, hsub hj, hne'⟩

/-- Charge an edge to its endpoints. A matching spends each vertex budget once. -/
theorem Matching.charge (h : Matching V M) (f : α → α → ℕ) (w : α → ℕ)
    (hw : ∀ i j, (i,j) ∈ M → f i j ≤ w i + w j) :
    edgeSum f M ≤ ∑ i ∈ V, w i := by
  induction h with
  | nil => exact Nat.zero_le _
  | @pair V i j M hi hj hne _ ih =>
    have htail := ih fun k l hkl => hw k l (List.mem_cons_of_mem _ hkl)
    have hhead := hw i j List.mem_cons_self
    have hi' := sum_erase_add V w hi
    have hj' := sum_erase_add (V.erase i) w (mem_erase.mpr ⟨hne.symm, hj⟩)
    rw [edgeSum]
    omega

/-- The insertion criterion depends only on the older graph and the new
crossing matching. Adjacent vertices can be newly introduced at any time. -/
inductive History (V : Finset α) : List (α × α) → Prop where
  | empty : History V []
  | insert {H M : List (α × α)} (old : History V H) (c : α → Bool)
    (hm : Matching V M) (hc : Uses (fun i j => c i ≠ c j) M)
    (hdeficit : crossing c H < M.length) : History V (M ++ H)

theorem History.mono (h : History V H) (hVU : V ⊆ U) : History U H := by
  induction h with
  | empty => exact .empty
  | insert _ c hm hc hdeficit ih => exact .insert ih c (hm.mono hVU) hc hdeficit

/-! ### Backward partition potential -/

section Partition

omit [DecidableEq α]

private def internal (p : α → List Bool) (H : List (α × α)) : ℕ :=
  edgeSum (fun i j => if p i = p j then 1 else 0) H

private def refineBy (p : α → List Bool) (c : α → Bool) (i : α) := c i :: p i

private def cell (V : Finset α) (p : α → List Bool) (i : α) :=
  V.filter fun j => p j = p i

private def rank (V : Finset α) (p : α → List Bool) (i : α) : ℕ :=
  Nat.log 2 (cell V p i).card

private def potential (V : Finset α) (p : α → List Bool) : ℕ :=
  ∑ i ∈ V, rank V p i

private theorem internal_refine (H : List (α × α)) (p : α → List Bool) (c : α → Bool) :
    internal p H ≤ internal (refineBy p c) H + crossing c H := by
  unfold internal crossing
  induction H with
  | nil => simp [edgeSum]
  | cons e H ih =>
    rcases e with ⟨i,j⟩
    simp only [edgeSum, refineBy, List.cons.injEq] at ih ⊢
    by_cases h : c i = c j
    · simp only [h, true_and, ↓reduceIte]
      omega
    · simp only [h, false_and, ↓reduceIte]
      split <;> omega

private theorem refined_subset (V : Finset α) (p : α → List Bool) (c : α → Bool) (i : α) :
    cell V (refineBy p c) i ⊆ cell V p i := by
  intro j hj
  obtain ⟨hm, he⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hm, (List.cons.inj he).2⟩

private theorem rank_drop (V : Finset α) (p p' : α → List Bool) {i : α} (hi : i ∈ V)
    (hhalf : (cell V p' i).card * 2 ≤ (cell V p i).card) :
    rank V p' i + 1 ≤ rank V p i := by
  have hn : 0 < (cell V p' i).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩
  unfold rank
  rw [← Nat.log_mul_base Nat.one_lt_two hn.ne']
  exact Nat.log_mono_right hhalf

private theorem split_charge (p : α → List Bool) (c : α → Bool)
    {i j : α} (hi : i ∈ V) (hj : j ∈ V) (hp : p i = p j) (hc : c i ≠ c j) :
    1 ≤ (rank V p i - rank V (refineBy p c) i) +
      (rank V p j - rank V (refineBy p c) j) := by
  classical
  let r := refineBy p c
  have heq : cell V p i = cell V p j := by simp [cell, hp]
  have hd : Disjoint (cell V r i) (cell V r j) := by
    refine disjoint_left.mpr fun k hki hkj => ?_
    have he : r i = r j := (mem_filter.mp hki).2.symm.trans (mem_filter.mp hkj).2
    exact hc (List.cons.inj he).1
  have hu : (cell V r i).card + (cell V r j).card ≤ (cell V p i).card := by
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (refined_subset V p c i)
      ((refined_subset V p c j).trans heq.symm.subset))
  change 1 ≤ (rank V p i - rank V r i) + (rank V p j - rank V r j)
  rcases le_total (cell V r i).card (cell V r j).card with h | h
  · have hi' := rank_drop V p r hi (by omega)
    omega
  · have hj' := rank_drop V p r hj (by rw [← heq]; omega)
    omega

end Partition

private theorem refine_budget (p : α → List Bool) (c : α → Bool)
    (hm : Matching V M) (hc : Uses (fun i j => c i ≠ c j) M) :
    internal p M + potential V (refineBy p c) ≤ potential V p := by
  let w := fun i => rank V p i - rank V (refineBy p c) i
  have hw (i : α) : w i + rank V (refineBy p c) i = rank V p i :=
    Nat.sub_add_cancel (Nat.log_mono_right (card_le_card (refined_subset V p c i)))
  have hsum : internal p M ≤ ∑ i ∈ V, w i := by
    apply hm.charge
    intro i j he
    obtain ⟨hi, hj, _⟩ := hm.ends he
    split
    · next hp => exact split_charge p c hi hj hp (hc i j he)
    · exact Nat.zero_le _
  unfold potential
  apply (Nat.add_le_add_right hsum _).trans
  rw [← sum_add_distrib]
  exact (sum_congr rfl (fun i _ => hw i)).le

private theorem backward (h : History V H) (p : α → List Bool) :
    2 * internal p H ≤ H.length + 4 * potential V p := by
  induction h generalizing p with
  | empty => simp [internal, edgeSum]
  | @insert H M _ c hm hc hdeficit ih =>
    have hsum : internal p (M ++ H) = internal p M + internal p H :=
      edgeSum_append _ M H
    rw [hsum, List.length_append]
    by_cases hsmall : 2 * internal p M ≤ M.length
    · have := ih p
      omega
    · have hprev := ih (refineBy p c)
      have hrem := internal_refine H p c
      have hbudget := refine_budget p c hm hc
      omega

/-- The total number of edge insertions, with multiplicity, over any finite
history. This bound also covers growing vertex sets by treating future labels
as isolated before their first use. -/
theorem insertion_bound (h : History V H) :
    H.length ≤ 4 * V.card * Nat.log 2 V.card := by
  have hflat : internal (fun _ => []) H = H.length := by
    clear h
    induction H with
    | nil => rfl
    | cons e H ih =>
      rcases e with ⟨i,j⟩
      simp only [internal, edgeSum, ↓reduceIte, List.length_cons] at ih ⊢
      omega
  have hp : potential V (fun _ => []) = V.card * Nat.log 2 V.card := by
    simp [potential, rank, cell]
  have ht := backward h (fun _ => [])
  rw [hflat, hp] at ht
  rw [Nat.mul_assoc]
  omega

/-! ### Completing visits and retaining earlier guarantees -/

variable {G : α → α → Prop} {K : List (α × α)}

/-- At the end of a visit, every matching crossing a single cut has at
most as many edges as the stored graph has occurrences across the cut. -/
def Covers (V : Finset α) (G : α → α → Prop) (H : List (α × α)) : Prop :=
  ∀ (c : α → Bool) (M : List (α × α)), Matching V M → Uses G M →
    Uses (fun i j => c i ≠ c j) M → M.length ≤ crossing c H

theorem Matching.filter (h : Matching V M) (b : α × α → Bool) :
    Matching V (M.filter b) := by
  induction h with
  | nil => exact .nil _
  | @pair V i j M hi hj hne _ ih =>
    rw [List.filter_cons]
    split
    · exact .pair hi hj hne ih
    · exact ih.mono ((erase_subset _ _).trans (erase_subset _ _))

omit [DecidableEq α] in
theorem filter_crossing_length (c : α → Bool) (H : List (α × α)) :
    (H.filter (fun e => decide (c e.1 ≠ c e.2))).length = crossing c H := by
  unfold crossing
  induction H with
  | nil => rfl
  | cons e H ih =>
    rcases e with ⟨i,j⟩
    rw [List.filter_cons, edgeSum]
    change (if decide (c i ≠ c j) then (i,j) :: _ else _).length = _
    by_cases h : c i = c j
    · rw [ite_eq_right (by simp [h]), ite_eq_left h, zero_add]
      exact ih
    · rw [ite_eq_left (by simp [h]), ite_eq_right h, List.length_cons, ih, Nat.add_comm]

/-- Arbitrary matchings may also contain edges not crossing the chosen cut. -/
theorem Covers.matching (h : Covers V G H) (c : α → Bool) (hm : Matching V M)
    (hg : Uses G M) : crossing c M ≤ crossing c H := by
  rw [← filter_crossing_length]
  apply h c _ (hm.filter _)
  · exact fun i j hij => hg i j (List.mem_filter.mp hij).1
  · exact fun _ _ hij => of_decide_eq_true (List.mem_filter.mp hij).2

/-- One complete visit, with no restriction on the priority among violated cuts. -/
inductive Visit (V : Finset α) (G : α → α → Prop) :
    List (α × α) → List (α × α) → Prop where
  | done {H : List (α × α)} (ok : Covers V G H) : Visit V G H H
  | step {H K M : List (α × α)} (c : α → Bool) (hm : Matching V M) (hg : Uses G M)
    (hc : Uses (fun i j => c i ≠ c j) M) (hdeficit : crossing c H < M.length)
    (rest : Visit V G (M ++ H) K) : Visit V G H K

theorem Visit.result (hv : Visit V G H K) (hVU : V ⊆ U) (hh : History U H) :
    History U K ∧ Covers V G K ∧ ∀ c, crossing c H ≤ crossing c K := by
  induction hv with
  | done h => exact ⟨hh, h, fun _ => le_rfl⟩
  | @step H K M c hm _ hc hdeficit _ ih =>
    obtain ⟨hh', hcov, hmono⟩ := ih (.insert hh c (hm.mono hVU) hc hdeficit)
    refine ⟨hh', hcov, fun d => le_trans ?_ (hmono d)⟩
    rw [crossing_append]
    exact Nat.le_add_left _ _

/-- Every choice of an additional legal batch strictly decreases the
remaining edge budget. -/
theorem budget_decreases (hh : History U H) (hVU : V ⊆ U) (c : α → Bool)
    (hm : Matching V M) (hc : Uses (fun i j => c i ≠ c j) M)
    (hdeficit : crossing c H < M.length) :
    4 * U.card * Nat.log 2 U.card - (M ++ H).length <
      4 * U.card * Nat.log 2 U.card - H.length := by
  have hb := insertion_bound (.insert hh c (hm.mono hVU) hc hdeficit)
  rw [List.length_append] at hb ⊢
  omega

theorem exists_visit (hVU : V ⊆ U) (G : α → α → Prop) (hh : History U H) :
    ∃ K, Visit V G H K := by
  classical
  generalize hn : 4 * U.card * Nat.log 2 U.card - H.length = n
  induction n using Nat.strong_induction_on generalizing H with
  | ind n ih =>
    by_cases hok : Covers V G H
    · exact ⟨H, .done hok⟩
    simp only [Covers, not_forall, not_le] at hok
    obtain ⟨c, M, hm, hg, hc, hdeficit⟩ := hok
    have hlt := (budget_decreases hh hVU c hm hc hdeficit).trans_eq hn
    obtain ⟨K, hK⟩ := ih _ hlt (.insert hh c (hm.mono hVU) hc hdeficit) rfl
    exact ⟨K, .step c hm hg hc hdeficit hK⟩

/-- A stream records the active vertex set and graph at each visit. -/
inductive Run : List (α × α) → List (Finset α × (α → α → Prop)) → List (α × α) → Prop where
  | nil (H : List (α × α)) : Run H [] H
  | cons {V : Finset α} {G : α → α → Prop} {H K L : List (α × α)}
    {T : List (Finset α × (α → α → Prop))}
    (head : Visit V G H K) (tail : Run K T L) : Run H ((V,G) :: T) L

variable {T : List (Finset α × (α → α → Prop))}

theorem Run.result (h : Run H T K) (ht : ∀ p ∈ T, p.1 ⊆ U) (hh : History U H) :
    History U K ∧ (∀ p ∈ T, Covers p.1 p.2 K) ∧ ∀ c, crossing c H ≤ crossing c K := by
  induction h with
  | nil => exact ⟨hh, by simp, fun _ => le_rfl⟩
  | @cons V G H M K T head _ ih =>
    obtain ⟨hm, hcov, hmono⟩ := head.result (ht _ List.mem_cons_self) hh
    obtain ⟨hk, htcov, htm⟩ := ih (fun p hp => ht p (List.mem_cons_of_mem _ hp)) hm
    refine ⟨hk, ?_, fun c => (hmono c).trans (htm c)⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · intro c L hL hG hc
      exact (hcov c L hL hG hc).trans (htm c)
    · exact htcov p hp

theorem exists_run (ht : ∀ p ∈ T, p.1 ⊆ U) (hh : History U H) : ∃ K, Run H T K := by
  induction T generalizing H with
  | nil => exact ⟨H, .nil _⟩
  | cons p T ih =>
    rcases p with ⟨V,G⟩
    obtain ⟨M, hM⟩ := exists_visit (ht _ List.mem_cons_self) G hh
    have hhist := (hM.result (ht _ List.mem_cons_self) hh).1
    obtain ⟨K, hK⟩ := ih (fun p hp => ht p (List.mem_cons_of_mem _ hp)) hhist
    exact ⟨K, .cons hM hK⟩

/-- A completed run exists on every finite stream, and every completed
run has the stated size and simultaneous crossing guarantees. -/
theorem sparse_graph (ht : ∀ p ∈ T, p.1 ⊆ U) :
    (∃ H, Run [] T H) ∧
    ∀ H, Run [] T H → H.length ≤ 4 * U.card * Nat.log 2 U.card ∧
      ∀ p ∈ T, Covers p.1 p.2 H := by
  refine ⟨exists_run ht .empty, ?_⟩
  intro H h
  obtain ⟨hh, hcov, _⟩ := h.result ht .empty
  exact ⟨insertion_bound hh, hcov⟩

/-! ### Current signed differences are determined by stored differences -/

/-- Undirected reachability via the stored occurrences. -/
def Connected (H : List (α × α)) : α → α → Prop :=
  Relation.EqvGen fun i j => (i,j) ∈ H

omit [DecidableEq α] in
private theorem crossing_zero (c : α → Bool) (hc : Uses (fun i j => c i = c j) H) :
    crossing c H = 0 := by
  unfold crossing
  induction H with
  | nil => rfl
  | cons e H ih =>
    rcases e with ⟨i,j⟩
    rw [edgeSum, ite_eq_left (hc i j List.mem_cons_self), zero_add]
    exact ih fun k l hkl => hc k l (List.mem_cons_of_mem _ hkl)

theorem Covers.connected (h : Covers V G H) {i j : α} (hi : i ∈ V) (hj : j ∈ V)
    (he : G i j) : Connected H i j := by
  classical
  by_contra hn
  let c := fun k => decide (Connected H i k)
  have hc (k l : α) (hkl : (k,l) ∈ H) : c k = c l := by
    have hed : Connected H k l := .rel k l hkl
    apply decide_eq_decide.mpr
    exact ⟨fun hk => .trans i k l hk hed, fun hl => .trans i l k hl (.symm k l hed)⟩
  have hzero := crossing_zero c (H := H) hc
  have hii : Connected H i i := .refl _
  have hne : i ≠ j := fun e => hn (e ▸ hii)
  have hm : Matching V [(i,j)] := .pair hi hj hne (.nil _)
  have h1 := h c [(i,j)] hm (by simpa [Uses] using he)
    (by simp [Uses, c, hii, hn])
  simp [hzero] at h1

/-- Two assignments agreeing on stored signed differences agree on each
eligible difference in the corresponding visit. -/
theorem Covers.determines (h : Covers V G H) {i j : α} (hi : i ∈ V) (hj : j ∈ V)
    (he : G i j) (x y : α → ℝ)
    (heq : ∀ k l, (k,l) ∈ H → x k - x l = y k - y l) :
    x i - x j = y i - y j := by
  have hp := h.connected hi hj he
  unfold Connected at hp
  clear hi hj he
  induction hp with
  | rel k l hkl => exact heq k l hkl
  | refl k => simp
  | symm k l _ ih => linarith only [ih]
  | trans k l m _ _ ih₁ ih₂ => linarith only [ih₁, ih₂]

end SFM.Crossing
