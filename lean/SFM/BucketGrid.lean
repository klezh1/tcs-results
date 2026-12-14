module

public import SFM.Bucket
public import SFM.SampleGrid

/-!
# Full-cut endpoint masses for the bucket-order change

Promoting either side of a cut gives two orders bracketing the old marginal
price at each label. Their absolute difference is exactly a row or column
of the full grid, even if the label crosses only part of the other side.
Successive promotions of low-order rank bits end in the target order.
-/

@[expose] public section

namespace SFM.Bucket

open Finset SignBase Greedy Interleave

noncomputable section

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [LinearOrder β] [LinearOrder γ]
variable {f : Finset α → ℝ} {D : ℝ} {y : α → ℝ}

/-- Move a cut first, preserving the internal order on both sides. -/
def promote (s : α ↪ β) (A : Finset α) : α ↪ ℕ ×ₗ β :=
  ⟨fun i => toLex (if i ∈ A then 0 else 1, s i), fun _ _ e =>
    s.injective (congrArg Prod.snd (toLex.injective e))⟩

omit [Fintype α] in
theorem promote_lt {s : α ↪ β} {A : Finset α} {i j : α} :
    promote s A i < promote s A j ↔
      (i ∈ A ∧ j ∉ A) ∨ ((i ∈ A ↔ j ∈ A) ∧ s i < s j) := by
  change toLex (if i ∈ A then (0 : ℕ) else 1, s i) <
    toLex (if j ∈ A then (0 : ℕ) else 1, s j) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [hi, hj]

def endpoint (s : α ↪ β) (f : Finset α → ℝ) (A : Finset α) (i : α) : ℝ :=
  |greedyOn (promote s A) f univ i - greedyOn (promote s Aᶜ) f univ i|

theorem endpoint_compl (s : α ↪ β) (f : Finset α → ℝ) (A : Finset α) (i : α) :
    endpoint s f Aᶜ i = endpoint s f A i := by
  rw [endpoint, compl_compl, endpoint, abs_sub_comm]

theorem bracket (hf : IsSubmodular f) (s : α ↪ β) {A : Finset α} {i : α} (hi : i ∈ A) :
    greedyOn (promote s Aᶜ) f univ i ≤ greedyOn s f univ i ∧
      greedyOn s f univ i ≤ greedyOn (promote s A) f univ i := by
  constructor
  · apply rank_marginal_le hf
    intro j hj
    by_cases h : j ∈ A <;> simp [promote_lt, hi, h, hj]
  · apply rank_marginal_le hf
    intro j hj
    exact ((promote_lt.mp hj).resolve_left (fun bad => bad.2 hi)).2

theorem endpoint_eq (hf : IsSubmodular f) (s : α ↪ β) {A : Finset α} {i : α} (hi : i ∈ A) :
    endpoint s f A i =
      greedyOn (promote s A) f univ i - greedyOn (promote s Aᶜ) f univ i := by
  have hh := bracket hf s hi
  exact abs_of_nonneg (sub_nonneg.mpr (hh.1.trans hh.2))

/-- The marginal change of one stable pass is bounded by its full endpoint mass. -/
theorem change_le_endpoint (hf : IsSubmodular f) (s : α ↪ β) (A : Finset α) (i : α) :
    |greedyOn (promote s A) f univ i - greedyOn s f univ i| ≤ endpoint s f A i := by
  by_cases hi : i ∈ A
  · obtain ⟨hl, hu⟩ := bracket hf s hi
    rw [endpoint_eq hf s hi, abs_of_nonneg (sub_nonneg.mpr hu)]
    exact sub_le_sub_left hl _
  · have hi' := mem_compl.mpr hi
    obtain ⟨hl, hu⟩ := bracket hf s hi'
    rw [compl_compl] at hl
    rw [← endpoint_compl, endpoint_eq hf s hi', compl_compl, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hl)]
    exact sub_le_sub_right hu _

/-- The endpoint mass is one four-corner read. -/
theorem endpoint_mass (hf : IsSubmodular f) (s : α ↪ β) {A : Finset α} {i : α}
    (hi : i ∈ A) :
    endpoint s f A i = mass f (A.filter fun j => s j < s i) {i} Aᶜ := by
  let P := A.filter fun j => s j < s i
  have ha : (univ.filter fun j => promote s A j < promote s A i) = P := by
    ext j
    simp [P, promote_lt, hi]
  have hb : (univ.filter fun j => promote s Aᶜ j < promote s Aᶜ i) = P ∪ Aᶜ := by
    ext j
    by_cases hj : j ∈ A <;> simp [P, promote_lt, hi, hj]
  have h₁ : P ∪ {i} = insert i P := by ext; simp
  have h₂ : insert i P ∪ Aᶜ = insert i (P ∪ Aᶜ) := insert_union _ _ _
  rw [endpoint_eq hf s hi]
  change f (insert i _) - f _ - (f (insert i _) - f _) = mass f P {i} Aᶜ
  rw [ha, hb, mass, h₁, h₂]
  ring

theorem endpoint_side (hf : IsSubmodular f) (he : f ∅ = 0) (s : α ↪ β) (A : Finset α) :
    ∑ i ∈ A, endpoint s f A i = f A + f Aᶜ - f univ := by
  have hp (U : Finset α) : ∑ i ∈ U, greedyOn (promote s U) f univ i = f U := by
    rw [greedyOn_prefix, he, sub_zero]
    intro i hi j hj
    have heq := (promote_lt.mp hj).resolve_left fun bad => bad.2 hi
    exact heq.1.mpr hi
  have heq := sum_add_sum_compl A (greedyOn (promote s Aᶜ) f univ)
  rw [hp, sum_greedyOn, he, sub_zero] at heq
  rw [sum_congr rfl (fun i hi => endpoint_eq hf s hi), sum_sub_distrib, hp]
  linarith only [heq]

theorem endpoint_total (hf : IsSubmodular f) (he : f ∅ = 0) (s : α ↪ β) (A : Finset α) :
    ∑ i, endpoint s f A i = 2 * (f A + f Aᶜ - f univ) := by
  have hswap : endpoint s f A = endpoint s f Aᶜ := funext fun i => (endpoint_compl s f A i).symm
  rw [← sum_add_sum_compl A, endpoint_side hf he]
  rw [show (∑ i ∈ Aᶜ, endpoint s f A i) = ∑ i ∈ Aᶜ, endpoint s f Aᶜ i from by rw [hswap]]
  rw [endpoint_side hf he, compl_compl]
  ring

section Radix

/-- The zero-based index of a label in an arbitrary target ordering. -/
def index (s : α ↪ β) (i : α) : ℕ := (univ.filter fun j => s j < s i).card

omit [DecidableEq α] in
theorem index_bound (s : α ↪ β) (i : α) : index s i < Fintype.card α := by
  rw [index, ← card_univ]
  apply card_lt_card
  exact (ssubset_iff_of_subset (subset_univ _)).mpr ⟨i, mem_univ _, by simp⟩

omit [DecidableEq α] in
theorem index_strict (s : α ↪ β) {i j : α} (h : s i < s j) : index s i < index s j := by
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, by simp⟩
  exact fun _ hk => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans h⟩

/-- Order after promoting the bottom `t` bits of the target index. -/
def stage (r : α ↪ ℕ) (s : α ↪ β) (t : ℕ) : α ↪ ℕ ×ₗ ℕ :=
  refineRank r fun i => index s i % 2 ^ t

def lowBit (s : α ↪ β) (t : ℕ) : Finset α :=
  univ.filter fun i => index s i / 2 ^ t % 2 = 0

omit [DecidableEq α] in
theorem stage_step (r : α ↪ ℕ) (s : α ↪ β) (t : ℕ) (i j : α) :
    stage r s (t + 1) i < stage r s (t + 1) j ↔
      (i ∈ lowBit s t ∧ j ∉ lowBit s t) ∨
      ((i ∈ lowBit s t ↔ j ∈ lowBit s t) ∧ stage r s t i < stage r s t j) := by
  simp only [stage, refineRank_lt, lowBit, mem_filter, mem_univ, true_and, Nat.mod_pow_succ]
  have hi := Nat.mod_lt (index s i) (show 0 < 2 ^ t by positivity)
  have hj := Nat.mod_lt (index s j) (show 0 < 2 ^ t by positivity)
  rcases Nat.mod_two_eq_zero_or_one (index s i / 2 ^ t) with ei | ei <;>
    rcases Nat.mod_two_eq_zero_or_one (index s j / 2 ^ t) with ej | ej <;>
    rw [ei, ej] <;> simp <;> omega

theorem greedy_congr (f : Finset α → ℝ) {r : α ↪ β} {s : α ↪ γ}
    (h : ∀ i j, r i < r j ↔ s i < s j) : greedyOn r f univ = greedyOn s f univ := by
  funext i
  have hp : (univ.filter fun j => r j < r i) = univ.filter fun j => s j < s i := by
    ext j
    simp [h]
  simp only [greedyOn, hp]

theorem stage_zero (f : Finset α → ℝ) (r : α ↪ ℕ) (s : α ↪ β) :
    greedyOn (stage r s 0) f univ = greedyOn r f univ := by
  apply greedy_congr
  intro i j
  simp [stage, refineRank_lt, Nat.mod_one]

theorem stage_end (f : Finset α → ℝ) (r : α ↪ ℕ) (s : α ↪ β) {L : ℕ}
    (hL : Fintype.card α ≤ 2 ^ L) :
    greedyOn (stage r s L) f univ = greedyOn s f univ := by
  apply greedy_congr
  intro i j
  rw [stage, refineRank_lt, Nat.mod_eq_of_lt ((index_bound s i).trans_le hL),
    Nat.mod_eq_of_lt ((index_bound s j).trans_le hL)]
  rcases lt_trichotomy (s i) (s j) with h | h | h
  · exact iff_of_true (.inl (index_strict s h)) h
  · have e := s.injective h
    simp [e]
  · have hl := index_strict s h
    simp [hl.ne', hl.not_gt, h.not_gt]

/-- Total incident mass in the bit passes, calculated at one proposed label. -/
def incident (r : α ↪ ℕ) (s : α ↪ β) (f : Finset α → ℝ) (L : ℕ) (i : α) : ℝ :=
  ∑ t ∈ range L, endpoint (stage r s t) f (lowBit s t) i

theorem incident_nonneg (r : α ↪ ℕ) (s : α ↪ β) (f : Finset α → ℝ) (L : ℕ) (i : α) :
    0 ≤ incident r s f L i := sum_nonneg fun _ _ => abs_nonneg _

theorem incident_dominates (hf : IsSubmodular f) (r : α ↪ ℕ) (s : α ↪ β) {L : ℕ}
    (hL : Fintype.card α ≤ 2 ^ L) (i : α) :
    |greedyOn s f univ i - greedyOn r f univ i| ≤ incident r s f L i := by
  let g (t : ℕ) := greedyOn (stage r s t) f univ i
  have ht : ∑ t ∈ range L, (g (t + 1) - g t) =
      greedyOn s f univ i - greedyOn r f univ i := by
    rw [sum_range_sub]
    simp only [g, stage_end f r s hL, stage_zero]
  rw [← ht]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  have hs : greedyOn (stage r s (t + 1)) f univ =
      greedyOn (promote (stage r s t) (lowBit s t)) f univ :=
    greedy_congr _ fun j k => (stage_step r s t j k).trans promote_lt.symm
  unfold g
  rw [hs]
  exact change_le_endpoint hf _ _ _

theorem Valid.incident_total (h : Valid f y D) (r : α ↪ ℕ) (s : α ↪ β) (L : ℕ) :
    ∑ i, incident r s f L i ≤ 2 * L * D := by
  unfold incident
  rw [sum_comm]
  calc
    _ ≤ ∑ _t ∈ range L, 2 * D := by
      refine sum_le_sum fun t _ => ?_
      rw [endpoint_total h.submod h.normalized]
      exact mul_le_mul_of_nonneg_left (h.width _) zero_le_two
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end Radix

end

end SFM.Bucket
