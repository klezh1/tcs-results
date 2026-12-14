module

public import SFM.Posterior
public import SFM.Transfer
public import Mathlib.Analysis.Convex.Radon

/-!
# A finite centerpoint algorithm for small exact subproblems

Choose a centerpoint of the remaining candidate indicators and order the labels
by decreasing coordinates. One prefix chain gives both a feasible answer and
a strict halfspace retaining every possible improvement. Finite Helly bounds
the number of survivors. Only the order of the centerpoint is used in queries.
-/

@[expose] public section
namespace SFM.Centerpoint
open Finset Posterior SignBase Widths Greedy

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

section Geometry

/-- Deleting fewer than a `1/(n+1)` fraction of the candidates leaves `z` in the
convex hull of the remaining indicator vectors. -/
def IsCenter (C : Finset (Finset α)) (z : α → ℝ) : Prop :=
  ∀ U ⊆ C, (Fintype.card α + 1) * U.card < C.card →
    z ∈ convexHull ℝ (bit '' (↑(C \ U) : Set (Finset α)))

variable {C D : Finset (Finset α)} {z : α → ℝ}

/-- The union of at most `n+1` small deletion sets cannot exhaust a nonempty family. -/
private theorem small_union (hC : C.Nonempty) (I : Finset (Finset (Finset α)))
    (hi : I.card ≤ Fintype.card α + 1)
    (hsmall : ∀ U ∈ I, (Fintype.card α + 1) * U.card < C.card) :
    (I.biUnion id).card < C.card := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simpa using card_pos.mpr hC
  let d := Fintype.card α + 1
  apply Nat.lt_of_mul_lt_mul_left (a := d)
  calc
    _ ≤ d * ∑ U ∈ I, U.card := Nat.mul_le_mul_left _ (card_biUnion_le (t := id))
    _ = ∑ U ∈ I, d * U.card := mul_sum _ _ _
    _ < ∑ _U ∈ I, C.card := sum_lt_sum_of_nonempty hI hsmall
    _ = I.card * C.card := sum_const_nat fun _ _ => rfl
    _ ≤ d * C.card := Nat.mul_le_mul_right _ hi

/-- Finite Helly applied to the hulls after all small deletions. -/
theorem exists_center (hC : C.Nonempty) : ∃ z, IsCenter C z := by
  let K := C.powerset.filter fun U => (Fintype.card α + 1) * U.card < C.card
  let F := fun U : Finset (Finset α) => convexHull ℝ (bit '' (↑(C \ U) : Set (Finset α)))
  have hc : ∀ U ∈ K, Convex ℝ (F U) := fun _ _ => convex_convexHull ℝ _
  have hint : ∀ I ⊆ K, I.card ≤ Module.finrank ℝ (α → ℝ) + 1 →
      (⋂ U ∈ I, F U).Nonempty := by
    intro I hI hn
    rw [Module.finrank_pi] at hn
    have hlt := small_union hC I hn (fun _ hu => (mem_filter.mp (hI hu)).2)
    obtain ⟨S, hs, hnS⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨bit S, Set.mem_iInter₂.mpr fun U hU => ?_⟩
    have hsu : S ∉ U := fun h => hnS (mem_biUnion.mpr ⟨U, hU, h⟩)
    exact subset_convexHull ℝ _ ⟨S, mem_sdiff.mpr ⟨hs, hsu⟩, rfl⟩
  obtain ⟨z, hz⟩ := Convex.helly_theorem' hc hint
  exact ⟨z, fun U hU hlt =>
    Set.mem_iInter₂.mp hz U (mem_filter.mpr ⟨mem_powerset.mpr hU, hlt⟩)⟩

theorem IsCenter.in_cube (hz : IsCenter C z) (hC : C.Nonempty) :
    (∀ i, 0 ≤ z i) ∧ (∀ i, z i ≤ 1) := by
  have h := hz ∅ (empty_subset _) (by simpa using card_pos.mpr hC)
  rw [sdiff_empty] at h
  have hs : bit '' (↑C : Set (Finset α)) ⊆ Set.Icc (0 : α → ℝ) 1 := by
    rintro _ ⟨S, _, rfl⟩
    exact ⟨bit_nonneg S, bit_le_one S⟩
  exact convexHull_min hs (convex_Icc (𝕜 := ℝ) _ _) h

/-- Every subset lying strictly on one side of a linear cut through the center
contains at most an `n/(n+1)` fraction of the candidates. -/
theorem IsCenter.strict_halfspace (hz : IsCenter C z) (hD : D ⊆ C) (g : α → ℝ)
    (hcut : ∀ S ∈ D, (∑ i ∈ S, g i) < ∑ i, z i * g i) :
    (Fintype.card α + 1) * D.card ≤ Fintype.card α * C.card := by
  by_contra! hbig
  have hsmall : (Fintype.card α + 1) * (C \ D).card < C.card := by
    have he := congrArg (fun m => (Fintype.card α + 1) * m) (card_sdiff_add_card_eq_card hD)
    simp only [mul_add, add_mul, one_mul] at he hbig ⊢
    omega
  have hmem := hz (C \ D) sdiff_subset hsmall
  rw [Finset.sdiff_sdiff_eq_self hD] at hmem
  let L := fun y : α → ℝ => ∑ i, y i * g i
  have hlin : IsLinearMap ℝ L := by
    constructor
    · intro x y
      simp only [L, Pi.add_apply, add_mul, sum_add_distrib]
    · intro a x
      simp only [L, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
  have hs : bit '' (↑D : Set (Finset α)) ⊆ {y | L y < L z} := by
    rintro _ ⟨S, hS, rfl⟩
    have he : L (bit S) = ∑ i ∈ S, g i := by
      simp only [L, bit, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
    exact he.trans_lt (hcut S hS)
  exact lt_irrefl (L z) (convexHull_min hs (convex_halfSpace_lt hlin (L z)) hmem)

end Geometry

abbrev Ranking (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)

section Prefixes
variable (r : Ranking α)

/-- The nonempty prefixes, indexed by their last element. They may be queried in any order. -/
def chain : List (Finset α) :=
  (univ : Finset α).toList.map fun i => insert i (univ.filter fun j => r j < r i)

@[simp] theorem length_chain : (chain r).length = Fintype.card α := by
  simp [chain]

theorem mem_chain_iff (S : Finset α) :
    S ∈ (∅ :: chain r) ↔ IsPrefix r.toEmbedding S := by
  simp only [chain, List.mem_cons, List.mem_map, Finset.mem_toList, mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact fun _ hm => False.elim (notMem_empty _ hm)
    · exact (marginal_prefixes r.toEmbedding i).2
  intro hpre
  rcases S.eq_empty_or_nonempty with h | h
  · exact .inl h
  obtain ⟨i, hi, hmax⟩ := exists_max_image S r h
  refine .inr ⟨i, ?_⟩
  ext j
  simp only [mem_insert, mem_filter, mem_univ, true_and]
  constructor
  · rintro (rfl | hlt)
    · exact hi
    · exact hpre i hi j hlt
  intro hj
  rcases (hmax j hj).eq_or_lt with he | hlt
  · exact .inl (r.injective he)
  · exact .inr hlt

/-- A lower bound for a candidate's value using only the prefix chain.
The offset is included even for unnormalized inputs. -/
def estimate (f : Finset α → ℝ) (S : Finset α) : ℝ :=
  f ∅ + ∑ i ∈ S, greedyOn r.toEmbedding f univ i

theorem estimate_le {f : Finset α → ℝ} (hf : IsSubmodular f) (S : Finset α) :
    estimate r f S ≤ f S := by
  calc
    _ ≤ f ∅ + ∑ i ∈ S, greedyOn r.toEmbedding f S i :=
      add_le_add le_rfl (sum_le_sum fun i _ => greedyOn_antitone r.toEmbedding hf (subset_univ S) i)
    _ = f S := by rw [sum_greedyOn]; ring

theorem prefix_le_center {z : α → ℝ} (hz : ∀ i, 0 ≤ z i) (hz' : ∀ i, z i ≤ 1)
    (hr : ∀ i j, r i < r j → z j ≤ z i) (f : Finset α → ℝ) (P : Finset α)
    (hmin : ∀ S, IsPrefix r.toEmbedding S → f P ≤ f S) :
    f P ≤ f ∅ + ∑ i, z i * greedyOn r.toEmbedding f univ i := by
  let h := fun S => f S - f ∅
  have h0 : h ∅ = 0 := sub_self _
  have he : greedyOn r.toEmbedding h univ = greedyOn r.toEmbedding f univ := by
    funext i
    simp only [greedyOn, h]
    ring
  have hl : f P - f ∅ ≤ ∑ i, z i * greedyOn r.toEmbedding f univ i := by
    calc
      _ = (∑ t ∈ cuts z, weight z t) * (f P - f ∅) := by rw [sum_weight hz', one_mul]
      _ ≤ ∑ t ∈ cuts z, weight z t * h (upperSet z t) := by
        rw [sum_mul]
        exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
          (sub_le_sub (hmin _ (threshold_prefix r.toEmbedding hr t)) le_rfl) (weight_pos ht).le
      _ = _ := by rw [← lovasz_eq_layers h0 hz, greedyOn_attains r.toEmbedding h0 z hr, he]
  linarith only [hl]

def survivors (C : Finset (Finset α)) (f : Finset α → ℝ) (P : Finset α) :
    Finset (Finset α) := C.filter fun S => estimate r f S < f P

theorem strict_improvement_survives {C : Finset (Finset α)} {f : Finset α → ℝ}
    (hf : IsSubmodular f) {S P : Finset α} (hS : S ∈ C) (hlt : f S < f P) :
    S ∈ survivors r C f P :=
  mem_filter.mpr ⟨hS, (estimate_le r hf S).trans_lt hlt⟩

/-- The order is fixed from the candidate family before any replies in the round.
The size bound holds for every real table and every cheapest prefix. -/
theorem exists_order (C : Finset (Finset α)) :
    ∃ r : Ranking α, ∀ (f : Finset α → ℝ) (P : Finset α),
      (∀ S, IsPrefix r.toEmbedding S → f P ≤ f S) →
      (Fintype.card α + 1) * (survivors r C f P).card ≤ Fintype.card α * C.card := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · exact ⟨Fintype.equivFin α, by simp [survivors]⟩
  obtain ⟨z, hz⟩ := exists_center hC
  obtain ⟨hz0, hz1⟩ := hz.in_cube hC
  obtain ⟨r, hr⟩ := exists_sorted z
  refine ⟨r, fun f P hmin => ?_⟩
  apply hz.strict_halfspace (filter_subset _ _) (greedyOn r.toEmbedding f univ)
  intro S hS
  have hlt : estimate r f S < f P := (mem_filter.mp hS).2
  unfold estimate at hlt
  exact lt_of_add_lt_add_left (hlt.trans_le (prefix_le_center r hz0 hz1 hr f P hmin))

end Prefixes

section Signs

/-- A test compares two observed entries or a candidate estimate against an entry. -/
abbrev Test (α : Type*) [Fintype α] :=
  (Finset α × Finset α) ⊕ (Ranking α × Finset α × Finset α)

abbrev Reply (α : Type*) [Fintype α] := Test α → Bool
abbrev Code (α : Type*) [Fintype α] := Finset (Finset α) → Reply α

/-- The signature is finite even when the oracle values are arbitrary reals. -/
theorem finite_code (α : Type*) [Fintype α] : Finite (Code α) := inferInstance

def compareEntries (f : Finset α → ℝ) : Reply α
  | .inl (S, T) => decide (f S < f T)
  | .inr (r, S, P) => decide (estimate r f S < f P)

/-- An unqueried address contributes zero to every comparison. -/
def visible (H : Finset (Finset α)) (f : Finset α → ℝ) (S : Finset α) : ℝ :=
  if S ∈ H then f S else 0

def tag (f : Finset α → ℝ) : Code α :=
  fun H => compareEntries (visible H f)

def observe (code : Code α) (H : List (Finset α)) : Reply α := code H.toFinset

/-- Observations depend on the input only through the queried values. -/
theorem observe_congr {f f' : Finset α → ℝ} (H : List (Finset α))
    (he : ∀ S ∈ H, f S = f' S) : observe (tag f) H = observe (tag f') H := by
  have hv : visible H.toFinset f = visible H.toFinset f' := by
    funext S
    by_cases h : S ∈ H
    · simp [visible, h, he S h]
    · simp [visible, h]
  exact congrArg compareEntries hv

def unitCoeff (S T : Finset α) : ℤ := if S = T then 1 else 0

/-- Integer coefficients of all tests. They do not involve the real centerpoint. -/
def coeff : Test α → Finset α → ℤ
  | .inl (S, T), A => unitCoeff S A - unitCoeff T A
  | .inr (r, S, P), A =>
      unitCoeff ∅ A + (∑ i ∈ S, let B := univ.filter fun j => r j < r i
        unitCoeff (insert i B) A - unitCoeff B A) - unitCoeff P A

omit [Fintype α] in
private theorem eval_unit (H : Finset (Finset α)) (f : Finset α → ℝ) (S : Finset α) :
    ∑ T ∈ H, (unitCoeff S T : ℝ) * f T = visible H f S := by
  simp only [unitCoeff, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
    zero_mul, sum_ite_eq, visible]

/-- Every bit of a reply is a strict sign test of an integer linear form supported
on the addresses in the current history. -/
theorem observe_iff (H : List (Finset α)) (f : Finset α → ℝ) (t : Test α) :
    observe (tag f) H t = true ↔
      (∑ T ∈ H.toFinset, (coeff t T : ℝ) * f T) < 0 := by
  rcases t with ⟨S, T⟩ | ⟨r, S, P⟩
  · simp only [observe, tag, compareEntries, Bool.decide_iff, coeff, Int.cast_sub, sub_mul,
      sum_sub_distrib, eval_unit, sub_neg]
  · simp only [observe, tag, compareEntries, Bool.decide_iff, coeff, Int.cast_sub, Int.cast_add,
      Int.cast_sum, sub_mul, add_mul, sum_mul, sum_sub_distrib, sum_add_distrib, eval_unit,
      sub_neg, estimate, greedyOn]
    rw [sum_comm (s := H.toFinset), sum_comm (s := H.toFinset)]
    simp only [eval_unit]
    rfl

end Signs

section Round

variable (r : Ranking α)

/-- A deterministic choice from the comparison bits alone. The fallback is for
impossible replies, so the strategy is defined on all branches. -/
def cheapest (a : Reply α) : Finset α := by
  classical
  exact if h : ∃ P, IsPrefix r.toEmbedding P ∧
      ∀ S, IsPrefix r.toEmbedding S → a (.inl (S, P)) = false then h.choose else ∅

theorem cheapest_spec (v : Finset α → ℝ) :
    IsPrefix r.toEmbedding (cheapest r (compareEntries v)) ∧
      ∀ S, IsPrefix r.toEmbedding S → v (cheapest r (compareEntries v)) ≤ v S := by
  have hex : ∃ P, IsPrefix r.toEmbedding P ∧
      ∀ S, IsPrefix r.toEmbedding S → compareEntries v (.inl (S, P)) = false := by
    obtain ⟨P, hP, hp⟩ := exists_min_image (∅ :: chain r).toFinset v ⟨∅, by simp⟩
    refine ⟨P, (mem_chain_iff r P).mp (List.mem_toFinset.mp hP), fun S hS => ?_⟩
    exact decide_eq_false_iff_not.mpr
      (not_lt.mpr (hp S (List.mem_toFinset.mpr ((mem_chain_iff r S).mpr hS))))
  rw [cheapest, dite_eq_left hex]
  exact ⟨hex.choose_spec.1, fun S hS =>
    le_of_not_gt (decide_eq_false_iff_not.mp (hex.choose_spec.2 S hS))⟩

def nextCandidates (C : Finset (Finset α)) (a : Reply α) : Finset (Finset α) :=
  C.filter fun S => a (.inr (r, S, cheapest r a))

def nextBest (b : Finset α) (a : Reply α) : Finset α :=
  if a (.inl (cheapest r a, b)) then cheapest r a else b

def nextHistory (H : List (Finset α)) : List (Finset α) :=
  (chain r).reverse ++ (∅ :: H)

theorem prefix_known (H : List (Finset α)) {S : Finset α} (hS : IsPrefix r.toEmbedding S) :
    S ∈ nextHistory r H := by
  rcases List.mem_cons.mp ((mem_chain_iff r S).mpr hS) with rfl | hs
  · simp [nextHistory]
  · exact List.mem_append.mpr (.inl (List.mem_reverse.mpr hs))

theorem nextCandidates_eq (C : Finset (Finset α)) (v : Finset α → ℝ) :
    nextCandidates r C (compareEntries v) = survivors r C v (cheapest r (compareEntries v)) := by
  ext S
  simp only [nextCandidates, survivors, mem_filter, compareEntries, Bool.decide_iff]

/-- Regardless of the unobserved entries, a complete chain makes the lower bounds exact
as linear forms on the observed entries. -/
theorem estimate_visible (H : List (Finset α)) (f : Finset α → ℝ) :
    estimate r (visible (nextHistory r H).toFinset f) = estimate r f := by
  have hv (S) (hS : IsPrefix r.toEmbedding S) :
      visible (nextHistory r H).toFinset f S = f S := by
    simp [visible, prefix_known r H hS]
  have hprices : greedyOn r.toEmbedding (visible (nextHistory r H).toFinset f) univ =
      greedyOn r.toEmbedding f univ := by
    funext i
    obtain ⟨ha, hb⟩ := marginal_prefixes r.toEmbedding i
    simp only [greedyOn, hv _ ha, hv _ hb]
  funext S
  rw [estimate, estimate, hprices, hv ∅ (by simp [IsPrefix])]

/-- Every set strictly better than the incumbent remains a candidate. -/
def Covers (f : Finset α → ℝ) (C : Finset (Finset α)) (b : Finset α) : Prop :=
  ∀ S, f S < f b → S ∈ C

theorem update_correct {f : Finset α → ℝ} (hf : IsSubmodular f)
    {C : Finset (Finset α)} {b : Finset α} (H : List (Finset α))
    (hb : b = ∅ ∨ b ∈ H) (hcover : Covers f C b) :
    let a := observe (tag f) (nextHistory r H)
    nextBest r b a ∈ nextHistory r H ∧ Covers f (nextCandidates r C a) (nextBest r b a) := by
  let v := visible (nextHistory r H).toFinset f
  let a := compareEntries v
  let P := cheapest r a
  have hb' : b ∈ nextHistory r H := List.mem_append.mpr (.inr (List.mem_cons.mpr hb))
  have hP : P ∈ nextHistory r H := prefix_known r H (cheapest_spec r v).1
  have hv (S) (hs : S ∈ nextHistory r H) : v S = f S := by simp [v, visible, hs]
  have hbest : nextBest r b a ∈ nextHistory r H ∧
      f (nextBest r b a) ≤ f b ∧ f (nextBest r b a) ≤ f P := by
    have he : nextBest r b a = if f P < f b then P else b := by
      change (if decide (v P < v b) then P else b) = _
      simp only [Bool.decide_iff, hv _ hP, hv _ hb']
    rw [he]
    split
    next h => exact ⟨hP, h.le, le_rfl⟩
    next h => exact ⟨hb', le_rfl, le_of_not_gt h⟩
  refine ⟨hbest.1, fun S hlt => ?_⟩
  change S ∈ nextCandidates r C (compareEntries v)
  rw [nextCandidates_eq]
  refine mem_filter.mpr ⟨hcover S (hlt.trans_le hbest.2.1), ?_⟩
  change estimate r v S < v P
  rw [hv _ hP]
  unfold v
  rw [estimate_visible]
  exact (estimate_le r hf S).trans_lt (hlt.trans_le hbest.2.2)

end Round

section Plans

open Transfer

variable {Q A Y B : Type} {d : ℕ}

/-- Ask a fixed nonempty list of addresses. Branch on the final observation,
which already includes comparisons across all previous addresses. -/
def batch (k : A → Plan Q A Y d) : (q : Q) → (L : List Q) → Plan Q A Y (d + L.length + 1)
  | q, [] => .query q k
  | q, p :: L => .query q (fun _ => batch k p L)

theorem run_batch (obs : B → List Q → A) (s : B) (H : List Q)
    (k : A → Plan Q A Y d) (q : Q) (L : List Q) :
    run obs s H (batch k q L) =
      run obs s (L.reverse ++ q :: H) (k (obs s (L.reverse ++ q :: H))) := by
  induction L generalizing q H with
  | nil => rfl
  | cons p L ih =>
    change run obs s (q :: H) (batch k p L) = _
    rw [ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

abbrev Tree (ι : Type) [Fintype ι] := Plan (Finset ι) (Reply ι) (Finset ι)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Compile one round into exactly `n+1` queries before the supplied continuation. -/
theorem chain_plan (r : Ranking ι) (k : Reply ι → Tree ι d) :
    ∃ t : Tree ι (d + (Fintype.card ι + 1)), ∀ (s : Code ι) (H : List (Finset ι)),
      run observe s H t = run observe s (nextHistory r H) (k (observe s (nextHistory r H))) := by
  rw [← length_chain r]
  exact ⟨batch k ∅ (chain r), fun s H => run_batch observe s H k _ _⟩

private theorem propagate_count {n c m j : ℕ} (hs : (n + 1) * m ≤ n * c)
    (h : (n + 1) ^ j ≤ n ^ j * m) : (n + 1) ^ (j + 1) ≤ n ^ (j + 1) * c := by
  calc
    _ = (n + 1) * (n + 1) ^ j := by ring
    _ ≤ (n + 1) * (n ^ j * m) := Nat.mul_le_mul_left _ h
    _ = n ^ j * ((n + 1) * m) := by ring
    _ ≤ n ^ j * (n * c) := Nat.mul_le_mul_left _ hs
    _ = _ := by ring

/-- A genuine query tree of bounded depth. If an improvement still exists after
`j` rounds, then the starting number of candidates was at least `((n+1)/n)^j`.
The integer inequality also makes sense at dimension zero. -/
theorem search_rounds (j : ℕ) (C : Finset (Finset ι)) (b : Finset ι) :
    ∃ t : Tree ι ((Fintype.card ι + 1) * j),
      ∀ (f : Finset ι → ℝ) (H : List (Finset ι)), IsSubmodular f →
        (b = ∅ ∨ b ∈ H) → Covers f C b → ∀ S,
        f S < f (run observe (tag f) H t) →
          (Fintype.card ι + 1) ^ j ≤ Fintype.card ι ^ j * C.card := by
  induction j generalizing C b with
  | zero =>
    refine ⟨.output b, fun f H _ _ hcover S hlt => ?_⟩
    have hne : C.Nonempty := ⟨S, hcover S hlt⟩
    simpa using card_pos.mpr hne
  | succ j ih =>
    rw [Nat.mul_succ]
    obtain ⟨r, hr⟩ := exists_order C
    let branch := fun a : Reply ι => (ih (nextCandidates r C a) (nextBest r b a)).choose
    obtain ⟨t, ht⟩ := chain_plan r branch
    refine ⟨t, fun f H hf hb hcover S hlt => ?_⟩
    rw [ht] at hlt
    let H' := nextHistory r H
    let a := observe (tag f) H'
    obtain ⟨hb', hcover'⟩ := update_correct r hf H hb hcover
    have hn := (ih (nextCandidates r C a) (nextBest r b a)).choose_spec f H' hf
      (.inr hb') hcover' S hlt
    apply propagate_count _ hn
    let v := visible H'.toFinset f
    change (Fintype.card ι + 1) * (nextCandidates r C (compareEntries v)).card ≤ _
    rw [nextCandidates_eq]
    exact hr v _ (cheapest_spec r v).2

end Plans

section Count

/-- An integer form of the two-term binomial lower bound. -/
private theorem growth (n j : ℕ) : (n + j) * n ^ j ≤ n * (n + 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (n + (j + 1)) * n ≤ (n + j) * (n + 1) := by
      calc
        _ ≤ (n + (j + 1)) * n + j := Nat.le_add_right _ _
        _ = _ := by ring
    calc
      _ = (n + (j + 1)) * n * n ^ j := by ring
      _ ≤ (n + j) * (n + 1) * n ^ j := Nat.mul_le_mul_right _ h
      _ = (n + j) * n ^ j * (n + 1) := by ring
      _ ≤ n * (n + 1) ^ j * (n + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

/-- Each block of at least `n` rounds halves the count. The extra round makes
the final inequality strict, including in dimensions zero and one. -/
theorem final_count (n k : ℕ) (hk : n ≤ k) :
    n ^ (n * k + 1) * 2 ^ n < (n + 1) ^ (n * k + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hd : 2 * n ^ k ≤ (n + 1) ^ k := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ = (n + n) * n ^ k := by ring
      _ ≤ (n + k) * n ^ k := Nat.mul_le_mul_right _ (Nat.add_le_add_left hk _)
      _ ≤ _ := growth n k
  have hp := Nat.pow_le_pow_left hd n
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k n] at hp
  calc
    _ = 2 ^ n * n ^ (n * k) * n := by ring
    _ ≤ (n + 1) ^ (n * k) * n := Nat.mul_le_mul_right n hp
    _ < (n + 1) ^ (n * k) * (n + 1) := Nat.mul_lt_mul_of_pos_left
      (Nat.lt_succ_self n) (Nat.pow_pos (Nat.succ_pos n))
    _ = _ := by rw [pow_succ]

/-- A single finite decision tree solves every real submodular table on the ground.
The input need not be normalized. `observe_iff` describes every allowed reply bit,
and the depth index of `Tree` is a hard bound on all paths. -/
theorem exact_plan (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ) (hk : Fintype.card ι ≤ k) :
    ∃ t : Tree ι ((Fintype.card ι + 1) * (Fintype.card ι * k + 1)),
      ∀ f : Finset ι → ℝ, IsSubmodular f →
        IsMinimizer f (Transfer.run observe (tag f) [] t) := by
  let C := (univ : Finset ι).powerset
  obtain ⟨t, ht⟩ := search_rounds (Fintype.card ι * k + 1) C ∅
  refine ⟨t, fun f hf S => le_of_not_gt fun hlt => ?_⟩
  have hcover : Covers f C ∅ := fun T _ => mem_powerset.mpr (subset_univ T)
  have hn := ht f [] hf (.inl rfl) hcover S hlt
  have hcard : C.card = 2 ^ Fintype.card ι := by simp [C]
  rw [hcard] at hn
  exact (final_count _ k hk).not_ge hn

/-- The cubic bound with blocks of exactly `n` rounds. -/
theorem cubic_plan (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ t : Tree ι ((Fintype.card ι + 1) * (Fintype.card ι ^ 2 + 1)),
      ∀ f : Finset ι → ℝ, IsSubmodular f →
        IsMinimizer f (Transfer.run observe (tag f) [] t) := by
  rw [sq]
  exact exact_plan ι _ le_rfl

end Count

end
end SFM.Centerpoint
