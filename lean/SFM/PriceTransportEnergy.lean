module
public import SFM.PriceTransportCount
import Mathlib.Tactic.Positivity

/-!
# Width of arbitrary signature cuts in a constant-count group

Couple two greedy orders by promoting the same mask in each. A
deterministic choice with low cost per resolved inversion exists because
every disagreeing pair has different signatures. Total cost is bounded
by a harmonic sum times the common residual.
-/

@[expose] public section
noncomputable section
namespace SFM.CountSort

open Finset Widths SignBase Greedy

universe v w

variable {α ι : Type*} {β : Type v} {γ : Type w}
  [LinearOrder β] [LinearOrder γ]
  [Fintype α] [DecidableEq α] {f : Finset α → ℝ}

def promote (r : α ↪ β) (A : Finset α) := sorted r (fun i ↦ if i ∈ A then 1 else 0)

omit [Fintype α] in
theorem promote_lt (r : α ↪ β) (A : Finset α) (i j : α) :
    promote r A i < promote r A j ↔
      (i ∈ A ∧ j ∉ A) ∨ ((i ∈ A ↔ j ∈ A) ∧ r i < r j) := by
  unfold promote
  rw [sorted_lt]
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [hi,hj]

theorem promote_sum (he : f ∅ = 0) (r : α ↪ β) (A : Finset α) :
    ∑ i ∈ A, greedyOn (promote r A) f univ i = f A := by
  rw [greedyOn_prefix _ f, he, sub_zero]
  intro i hi j hj
  rw [promote_lt] at hj
  exact hj.elim And.left (fun h ↦ h.1.mpr hi)

def dist (f : Finset α → ℝ) (r : α ↪ β) (s : α ↪ γ) :=
  ∑ i, |greedyOn r f univ i - greedyOn s f univ i|

theorem promote_dist (hf : IsSubmodular f) (he : f ∅ = 0) (r : α ↪ β) (A : Finset α) :
    dist f r (promote r A) = 2 * residual f (greedyOn r f univ) A := by
  let y := greedyOn r f univ
  let z := greedyOn (promote r A) f univ
  have h (i : α) :
      |y i - z i| = (if i ∈ A then 2 * (z i - y i) else 0) + (y i - z i) := by
    by_cases hi : i ∈ A
    · have hp : y i ≤ z i := by
        apply Bucket.rank_marginal_le hf
        intro j hj
        rw [promote_lt] at hj
        exact hj.elim (fun h ↦ False.elim (h.2 hi)) And.right
      rw [abs_of_nonpos (sub_nonpos.mpr hp), ite_eq_left hi]
      ring
    · have hp : z i ≤ y i := by
        apply Bucket.rank_marginal_le hf
        intro j hj
        rw [promote_lt]
        by_cases hj' : j ∈ A
        · exact Or.inl ⟨hj',hi⟩
        · exact Or.inr ⟨iff_of_false hj' hi,hj⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hp), ite_eq_right hi, zero_add]
  change ∑ i, |y i - z i| = 2 * (f A - ∑ i ∈ A, y i)
  simp_rw [h]
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    ← mul_sum, sum_sub_distrib, sum_sub_distrib, promote_sum he r A,
    (isBase_greedyOn r hf he).2, (isBase_greedyOn (promote r A) hf he).2, sub_self, add_zero]

def unresolved (r : α ↪ β) (s : α ↪ γ) : Finset (α × α) :=
  univ.filter fun p ↦ r p.1 < r p.2 ∧ s p.2 < s p.1

omit [DecidableEq α] in
@[simp] theorem unresolved_mem (r : α ↪ β) (s : α ↪ γ) (i j : α) :
    (i,j) ∈ unresolved r s ↔ r i < r j ∧ s j < s i := by simp [unresolved]

def hit (U : Finset (α × α)) (A : Finset α) :=
  U.filter fun p ↦ ¬ (p.1 ∈ A ↔ p.2 ∈ A)

omit [Fintype α] in
theorem hit_sub (U : Finset (α × α)) (A : Finset α) : hit U A ⊆ U :=
  filter_subset _ _

theorem progress (r : α ↪ β) (s : α ↪ γ) (A : Finset α) :
    unresolved (promote r A) (promote s A) =
      unresolved r s \ hit (unresolved r s) A := by
  ext ⟨i,j⟩
  simp only [unresolved_mem, promote_lt, mem_sdiff, hit, mem_filter]
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [hi,hj]

theorem finish (r : α ↪ β) (s : α ↪ γ) (f : Finset α → ℝ)
    (h : unresolved r s = ∅) : dist f r s = 0 := by
  have hh (i j : α) : r i < r j ↔ s i < s j := by
    constructor
    · intro hr
      rcases lt_trichotomy (s i) (s j) with h' | he | h'
      · exact h'
      · exact False.elim (hr.ne (congrArg r (s.injective he)))
      · have := (unresolved_mem r s i j).mpr ⟨hr,h'⟩
        simp [h] at this
    · intro hs
      rcases lt_trichotomy (r i) (r j) with h' | he | h'
      · exact h'
      · exact False.elim (hs.ne (congrArg s (r.injective he)))
      · have := (unresolved_mem r s j i).mpr ⟨h',hs⟩
        simp [h] at this
  simp [dist, greedyOn, hh]

variable [Fintype ι] (M : ι → Finset α)

theorem energy_invariant (hc : ∀ i j, count M i = count M j)
    {y z : α → ℝ} (hy : IsBase f y) (hz : IsBase f z) :
    energy M f y = energy M f z := by
  rw [energy_eq, energy_eq]
  by_cases h : Nonempty α
  · obtain ⟨i⟩ := h
    simp_rw [fun j ↦ hc j i, ← mul_sum, hy.2, hz.2]
  · let _ : IsEmpty α := not_nonempty_iff.mp h
    simp

/-- Every tile has the same interior order on the two sides. -/
def Agree (r : α ↪ β) (s : α ↪ γ) :=
  ∀ i j, (∀ m, i ∈ M m ↔ j ∈ M m) → (r i < r j ↔ s i < s j)

omit [Fintype α] [Fintype ι] in
theorem agree_promote (r : α ↪ β) (s : α ↪ γ) (h : Agree M r s) (m : ι) :
    Agree M (promote r (M m)) (promote s (M m)) := by
  intro i j hij
  rw [promote_lt, promote_lt, h i j hij]

theorem covers (r : α ↪ β) (s : α ↪ γ) (h : Agree M r s) :
    ∀ p ∈ unresolved r s, ∃ m, p ∈ hit (unresolved r s) (M m) := by
  rintro ⟨i,j⟩ hp
  have he := (unresolved_mem r s i j).mp hp
  by_contra! hn
  have ha (m : ι) : i ∈ M m ↔ j ∈ M m := by
    by_contra hno
    exact hn m (mem_filter.mpr ⟨hp,hno⟩)
  exact he.2.not_gt ((h i j ha).mp he.1)

omit [Fintype α] in
private theorem total_hits (U : Finset (α × α)) (h : ∀ p ∈ U, ∃ m, p ∈ hit U (M m)) :
    (U.card : ℝ) ≤ ∑ m, ((hit U (M m)).card : ℝ) := by
  calc
    _ = ∑ _ ∈ U, (1 : ℝ) := by simp
    _ ≤ ∑ p ∈ U, ∑ m, if ¬ (p.1 ∈ M m ↔ p.2 ∈ M m) then (1 : ℝ) else 0 := by
      refine sum_le_sum ?_
      intro p hp
      obtain ⟨m,hm⟩ := h p hp
      let a (l : ι) : ℝ := if ¬ (p.1 ∈ M l ↔ p.2 ∈ M l) then 1 else 0
      have he : a m = 1 := ite_eq_left (mem_filter.mp hm).2
      refine he.ge.trans ?_
      exact single_le_sum (f := a) (fun l _ ↦ by unfold a; split <;> norm_num) (mem_univ m)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_boole _ _

omit [Fintype α] in
/-- One mask has cost per resolved pair at most the current average. -/
theorem low_cost (U : Finset (α × α)) (hu : U.Nonempty)
    (h : ∀ p ∈ U, ∃ m, p ∈ hit U (M m)) (c : ι → ℝ) (hc : ∀ m, 0 ≤ c m) :
    ∃ m, (hit U (M m)).Nonempty ∧
      c m * U.card ≤ (∑ l, c l) * (hit U (M m)).card := by
  have hcount := total_hits M U h
  by_contra! hn
  let C := ∑ l, c l
  have hC : 0 ≤ C := sum_nonneg fun i _ ↦ hc i
  have ha : (∑ m, C * (hit U (M m)).card) < ∑ m, c m * U.card := by
    apply sum_lt_sum
    · intro m _
      rcases (hit U (M m)).eq_empty_or_nonempty with he | hne
      · rw [he,card_empty,Nat.cast_zero,mul_zero]
        exact mul_nonneg (hc _) (Nat.cast_nonneg _)
      · exact (hn m hne).le
    obtain ⟨p,hp⟩ := hu
    obtain ⟨m,hm⟩ := h p hp
    exact ⟨m,mem_univ _,hn m ⟨p,hm⟩⟩
  rw [← mul_sum,← sum_mul] at ha
  exact ha.not_ge (mul_le_mul_of_nonneg_left hcount hC)

def harmonic (n : ℕ) := ∑ i ∈ range n, 1 / ((i : ℝ) + 1)

theorem harmonic_le {n m : ℕ} (h : n ≤ m) :
    harmonic n ≤ (Nat.clog 2 m : ℝ) + 1 := by
  have hp := PermutationClock.harmonic_bound m
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 1 / ((i : ℝ) + 1))] at hp
  exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun i _ _ ↦ by positivity)) hp

theorem harmonic_step {n m : ℕ} (hm : m ≤ n) :
    harmonic (n-m) + (m : ℝ) / n ≤ harmonic n := by
  have ha : harmonic n = harmonic (n-m) +
      ∑ i ∈ range m, 1 / (((n-m+i : ℕ) : ℝ) + 1) := by
    simpa only [Nat.sub_add_cancel hm, harmonic] using
      sum_range_add (fun i ↦ 1 / ((i : ℝ) + 1)) (n-m) m
  rw [ha]
  apply add_le_add le_rfl
  calc
    (m : ℝ) / n = ∑ _i ∈ range m, 1 / (n : ℝ) := by
      rw [sum_const,card_range,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := by
      refine sum_le_sum fun i hi ↦ one_div_le_one_div_of_le (by positivity) ?_
      have hi' := mem_range.mp hi
      exact_mod_cast (show n - m + i + 1 ≤ n by omega)

theorem triangle (f : Finset α → ℝ) (r : α ↪ β) (s : α ↪ γ) (A : Finset α) :
    dist f r s ≤ dist f (promote r A) (promote s A) +
      dist f r (promote r A) + dist f s (promote s A) := by
  unfold dist
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have aux (x y z t : ℝ) : |x - y| ≤ |z - t| + |x - z| + |y - t| := by
    have h := abs_sub_le z t y
    rw [abs_sub_comm t y] at h
    linarith only [h,abs_sub_le x z y]
  apply aux

private theorem coupled (hf : IsSubmodular f) (he : f ∅ = 0)
    (hc : ∀ i j, count M i = count M j) (n : ℕ) :
    ∀ {B : Type v} {C : Type w} [LinearOrder B] [LinearOrder C]
      (r : α ↪ B) (s : α ↪ C), (unresolved r s).card = n → Agree M r s →
      dist f r s ≤ 4 * energy M f (greedyOn r f univ) * harmonic n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B C _ _ r s hn h
    let U := unresolved r s
    rcases U.eq_empty_or_nonempty with hu | hu
    · have hz : n = 0 := hn.symm.trans (card_eq_zero.mpr hu)
      rw [finish r s f hu, hz]
      simp [harmonic]
    let y := greedyOn r f univ
    let z := greedyOn s f univ
    have hy := isBase_greedyOn r hf he
    have hz := isBase_greedyOn s hf he
    let c (m : ι) := residual f y (M m) + residual f z (M m)
    have hsum : (∑ m, c m) = 2 * energy M f y := by
      unfold c
      rw [sum_add_distrib, two_mul]
      exact congrArg (fun t ↦ energy M f y + t) (energy_invariant M hc hz hy)
    obtain ⟨m, hm, hw⟩ := low_cost M U hu (covers M r s h) c
      (fun _ ↦ add_nonneg (residual_nonneg hy _) (residual_nonneg hz _))
    let k := (hit U (M m)).card
    have hk : 0 < k := card_pos.mpr hm
    have hb : k ≤ n := (card_le_card (hit_sub U (M m))).trans hn.le
    have hn' : U.card = n := hn
    have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (hk.trans_le hb)
    rw [hsum,hn'] at hw
    have hd : dist f r (promote r (M m)) + dist f s (promote s (M m)) ≤
        4 * energy M f y * ((k : ℝ) / n) := by
      rw [promote_dist hf he,promote_dist hf he,← mul_add,← mul_div_assoc,le_div_iff₀ hpos]
      change 2 * c m * (n : ℝ) ≤ _
      change c m * (n : ℝ) ≤ 2 * energy M f y * (k : ℝ) at hw
      linarith only [hw]
    have heq : (unresolved (promote r (M m)) (promote s (M m))).card = n-k := by
      rw [progress,card_sdiff_of_subset (hit_sub _ _)]
      change U.card - k = n-k
      rw [hn']
    have ht := ih (n-k) (by omega) (promote r (M m)) (promote s (M m))
      heq (agree_promote M r s h m)
    rw [energy_invariant M hc (isBase_greedyOn _ hf he) hy] at ht
    refine (triangle f r s (M m)).trans ?_
    rw [add_assoc]
    refine (add_le_add ht hd).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (harmonic_step hb)
      (mul_nonneg (by norm_num) (energy_nonneg M hy))

/-- Arbitrary tied interiors are allowed, provided the two orders agree
there. The sorting comparison holds even if the number of masks is large. -/
theorem distance_bound (hf : IsSubmodular f) (he : f ∅ = 0)
    (hc : ∀ i j, count M i = count M j) (r : α ↪ β) (s : α ↪ γ)
    (h : Agree M r s) :
    dist f r s ≤ 4 * energy M f (greedyOn r f univ) *
      ((Nat.clog 2 (Fintype.card α ^ 2) : ℝ) + 1) := by
  have hn : (unresolved r s).card ≤ Fintype.card α ^ 2 := by
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_prod, sq]
  exact (coupled M hf he hc _ r s rfl h).trans (mul_le_mul_of_nonneg_left
    (harmonic_le hn) (mul_nonneg (by norm_num) (energy_nonneg M (isBase_greedyOn r hf he))))

def TileCut (A : Finset α) :=
  ∀ i j, (∀ m, i ∈ M m ↔ j ∈ M m) → (i ∈ A ↔ j ∈ A)

theorem residual_bound (hf : IsSubmodular f) (he : f ∅ = 0)
    (hc : ∀ i j, count M i = count M j) (r : α ↪ β) (A : Finset α) (ha : TileCut M A) :
    2 * residual f (greedyOn r f univ) A ≤ 4 * energy M f (greedyOn r f univ) *
      ((Nat.clog 2 (Fintype.card α ^ 2) : ℝ) + 1) := by
  rw [← promote_dist hf he]
  apply distance_bound M hf he hc
  intro i j hij
  rw [promote_lt, ha i j hij]
  simp

/-- Constant count controls every cut of the signature quotient. -/
theorem width_bound (hf : IsSubmodular f) (he : f ∅ = 0)
    (hc : ∀ i j, count M i = count M j) {y : α → ℝ} (hy : IsBase f y)
    (A : Finset α) (ha : TileCut M A) :
    f A + f Aᶜ - f univ ≤ 4 * energy M f y *
      ((Nat.clog 2 (Fintype.card α ^ 2) : ℝ) + 1) := by
  let r := (Fintype.equivFin α).toEmbedding
  have ha' : TileCut M Aᶜ := by
    intro i j hij
    simp only [mem_compl, ha i j hij]
  have hu := residual_bound M hf he hc r A ha
  have hv := residual_bound M hf he hc r Aᶜ ha'
  rw [energy_invariant M hc hy (isBase_greedyOn r hf he)]
  have hs := sum_add_sum_compl A (greedyOn r f univ)
  rw [(isBase_greedyOn r hf he).2] at hs
  unfold residual at hu hv
  linarith only [hu,hv,hs]

end SFM.CountSort
