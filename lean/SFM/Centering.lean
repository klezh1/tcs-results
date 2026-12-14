module

public import SFM.Pressure

/-!
# Matching bounds for weighted disagreements

An arbitrary nonnegative directed matrix has at most the row and column
budgets times the size of any cover on a specified set of pairs. A maximal
matching gives such a cover. This is a pointwise assertion, so the matrix
can be chosen after seeing other information about the input.

For stochastic centering this controls the squared norm on each retained
binary input. A finite mixture of averaging operators on partitions has
both marginal bounds equal to one.
-/

@[expose] public section

noncomputable section

namespace SFM.Centering

open Finset Posterior Pressure

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- A matching of size `k` in the indicated relation. Removing both endpoints
precludes all repetitions, including repetitions in the reverse role. -/
inductive HasMatching (E : α → α → Prop) : Finset α → ℕ → Prop where
  | empty (V : Finset α) : HasMatching E V 0
  | add {V : Finset α} {i j : α} {k : ℕ} (hi : i ∈ V) (hj : j ∈ V) (hne : i ≠ j)
      (he : E i j) (tail : HasMatching E ((V.erase i).erase j) k) : HasMatching E V (k + 1)

/-- Both ends of a greedy matching cover the entire relation. -/
theorem matching_cover (E : α → α → Prop) (hloop : ∀ i ∈ V, ¬ E i i) :
    ∃ k, HasMatching E V k ∧ ∃ C : Finset α, C ⊆ V ∧ C.card ≤ 2 * k ∧
      ∀ i ∈ V, ∀ j ∈ V, E i j → i ∈ C ∨ j ∈ C := by
  classical
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases h : ∃ i ∈ V, ∃ j ∈ V, E i j
    · obtain ⟨i, hi, j, hj, he⟩ := h
      have hij : i ≠ j := by rintro rfl; exact hloop i hi he
      let U := (V.erase i).erase j
      have hs : U ⊆ V := (erase_subset _ _).trans (erase_subset _ _)
      have hlt : U ⊂ V := ssubset_def.mpr ⟨hs, fun hn ↦
        (mem_erase.mp (mem_erase.mp (hn hi)).2).1 rfl⟩
      obtain ⟨k, hm, C, hc, hsize, hcover⟩ := ih U hlt (fun x hx ↦ hloop x (hs hx))
      refine ⟨k + 1, .add hi hj hij he hm, insert i (insert j C),
        insert_subset hi (insert_subset hj (hc.trans hs)), ?_, ?_⟩
      · have ha := card_insert_le i (insert j C)
        have hb := card_insert_le j C
        omega
      · intro a ha b hb hab
        by_cases h₁ : a ∈ insert i (insert j C)
        · exact .inl h₁
        by_cases h₂ : b ∈ insert i (insert j C)
        · exact .inr h₂
        simp only [mem_insert, not_or] at h₁ h₂
        have ha' : a ∈ U := mem_erase.mpr ⟨h₁.2.1, mem_erase.mpr ⟨h₁.1, ha⟩⟩
        have hb' : b ∈ U := mem_erase.mpr ⟨h₂.2.1, mem_erase.mpr ⟨h₂.1, hb⟩⟩
        exact False.elim ((hcover a ha' b hb' hab).elim h₁.2.2 h₂.2.2)
    · exact ⟨0, .empty V, ∅, empty_subset _, by simp,
        fun i hi j hj he ↦ False.elim (h ⟨i, hi, j, hj, he⟩)⟩

variable {W : α → α → ℝ} {R B : ℝ}

/-- Both caps are pointwise upper bounds. The matrix need not be symmetric. -/
structure Marginals (V : Finset α) (W : α → α → ℝ) (R B : ℝ) : Prop where
  nonneg : ∀ i ∈ V, ∀ j ∈ V, 0 ≤ W i j
  row : ∀ i ∈ V, ∑ j ∈ V, W i j ≤ R
  col : ∀ j ∈ V, ∑ i ∈ V, W i j ≤ B

/-- Total weight of any event on ordered pairs with a cover `C`. -/
theorem cover_weight (h : Marginals V W R B) (E : α → α → Prop) [DecidableRel E]
    {C : Finset α} (hc : C ⊆ V)
    (he : ∀ i ∈ V, ∀ j ∈ V, E i j → i ∈ C ∨ j ∈ C) :
    (∑ i ∈ V, ∑ j ∈ V, if E i j then W i j else 0) ≤ (C.card : ℝ) * (R + B) := by
  have hrow : ∑ i ∈ V, ∑ j ∈ V, (if i ∈ C then W i j else 0) ≤ (C.card : ℝ) * R := by
    simp only [sum_ite_irrel, sum_const_zero, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr hc]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul C (fun i ↦ ∑ j ∈ V, W i j) R
      (fun i hi ↦ h.row i (hc hi))
  have hcol : ∑ i ∈ V, ∑ j ∈ V, (if j ∈ C then W i j else 0) ≤ (C.card : ℝ) * B := by
    rw [sum_comm]
    simp only [sum_ite_irrel, sum_const_zero, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr hc]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul C (fun j ↦ ∑ i ∈ V, W i j) B
      (fun j hj ↦ h.col j (hc hj))
  rw [mul_add]
  refine le_trans ?_ (add_le_add hrow hcol)
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro i hi
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro j hj
  have hn := h.nonneg i hi j hj
  by_cases hij : E i j
  · rw [ite_eq_left hij]
    rcases he i hi j hj hij with h₁ | h₂
    · rw [ite_eq_left h₁]
      exact le_add_of_nonneg_right (by split; exact hn; exact le_rfl)
    · rw [ite_eq_left h₂]
      exact le_add_of_nonneg_left (by split; exact hn; exact le_rfl)
  · rw [ite_eq_right hij]
    exact add_nonneg (by split; exact hn; exact le_rfl) (by split; exact hn; exact le_rfl)

/-- The uniform weight bound from a hard matching bound on the realized event. -/
theorem matching_weight (h : Marginals V W R B) (hcap : 0 ≤ R + B)
    (E : α → α → Prop) [DecidableRel E] (hloop : ∀ i ∈ V, ¬ E i i)
    {K : ℝ} (hm : ∀ k, HasMatching E V k → (k : ℝ) ≤ K) :
    (∑ i ∈ V, ∑ j ∈ V, if E i j then W i j else 0) ≤ 2 * K * (R + B) := by
  obtain ⟨k, hk, C, hc, hs, he⟩ := matching_cover E hloop
  apply le_trans (cover_weight h E hc he)
  apply mul_le_mul_of_nonneg_right _ hcap
  have hsize : (C.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hs
  linarith only [hsize, hm k hk]

/-! ## The norm of centered bits -/

/-- The conditional matrix need only be stochastic, column bounded and
supported at the radius where the matching bound applies. -/
theorem centered_norm (P : α → Row V) (X : Finset α) (d : α → α → ℝ) (r : ℝ)
    (hcol : ∀ j ∈ V, ∑ i ∈ V, (P i).coeff j ≤ B) (hB : 0 ≤ B)
    (hsupp : ∀ i ∈ V, ∀ j ∈ V, r < d i j → (P i).coeff j = 0)
    {K : ℝ} (hm : ∀ k, HasMatching (fun i j ↦ d i j ≤ r ∧ bit X i ≠ bit X j) V k → (k : ℝ) ≤ K) :
    ∑ i ∈ V, (bit X i - (P i).avg (bit X)) ^ 2 ≤ 2 * K * (1 + B) := by
  have h : Marginals V (fun i ↦ (P i).coeff) 1 B :=
    ⟨fun i _ ↦ (P i).nonneg, fun i _ ↦ (P i).total.le, hcol⟩
  refine le_trans ?_ (matching_weight h (add_nonneg zero_le_one hB)
    (fun i j ↦ d i j ≤ r ∧ bit X i ≠ bit X j) (fun _ _ he ↦ he.2 rfl) hm)
  refine sum_le_sum ?_
  intro i hi
  have hrow := (P i).avg_between (g := bit X) fun v _ ↦ ⟨bit_nonneg X v, bit_le_one X v⟩
  have ha : |(P i).avg (bit X) - bit X i| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ (bit_nonneg X i)).trans hrow.2,
      (sub_le_self _ hrow.1).trans (bit_le_one X i)⟩
  rw [← sq_abs, abs_sub_comm, sq]
  refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ha)
    (le_trans ((P i).deviation (bit X) (bit X i)) ?_)
  refine sum_le_sum ?_
  intro j hj
  by_cases hc : d i j ≤ r
  · by_cases he : bit X i = bit X j
    · simp [he]
    rw [ite_eq_left (And.intro hc he)]
    exact mul_le_of_le_one_right ((P i).nonneg j hj) (disagreement_le_one X j i)
  · simp [hc, hsupp i hi j hj (lt_of_not_ge hc)]

/-! ## Finite mixtures of partition averages -/

variable {Ω : Type*} {T : Finset Ω} (p : Row T) (parts : Ω → α → Row V)

/-- Average a row over a finite distribution of partitions. -/
def mixture (i : α) : Row V where
  coeff j := p.avg fun o ↦ (parts o i).coeff j
  nonneg j hj := sum_nonneg fun o ho ↦ mul_nonneg (p.nonneg o ho) ((parts o i).nonneg j hj)
  total := by
    unfold Row.avg
    rw [sum_comm]
    simp only [← mul_sum, Row.total, mul_one]

omit [DecidableEq α] in
theorem mixture_column (hs : ∀ o ∈ T, ∀ i ∈ V, ∀ j ∈ V, (parts o i).coeff j = (parts o j).coeff i)
    (j : α) (hj : j ∈ V) : (∑ i ∈ V, (mixture p parts i).coeff j) = 1 := by
  rw [← (mixture p parts j).total]
  refine sum_congr rfl ?_
  intro i hi
  exact sum_congr rfl fun o ho ↦ by simp only [hs o ho i hi j hj]

omit [DecidableEq α] in
theorem mixture_support (d : α → α → ℝ) (r : ℝ)
    (hs : ∀ o ∈ T, ∀ i ∈ V, ∀ j ∈ V, r < d i j → (parts o i).coeff j = 0)
    (i : α) (hi : i ∈ V) (j : α) (hj : j ∈ V) (hd : r < d i j) :
    (mixture p parts i).coeff j = 0 := by
  exact sum_eq_zero fun o ho ↦ by simp only [hs o ho i hi j hj hd, mul_zero]

omit [DecidableEq α] in
/-- If the two rows coincide within a part, their averaged distance is at
most twice the probability that the two labels are separated. -/
theorem mixture_distance (i j : α) (separated : Ω → Bool)
    (he : ∀ o ∈ T, separated o = false → parts o i = parts o j) :
    (∑ k ∈ V, |(mixture p parts i).coeff k - (mixture p parts j).coeff k|) ≤
      2 * p.avg (fun o ↦ if separated o then 1 else 0) := by
  calc
    _ ≤ ∑ k ∈ V, ∑ o ∈ T, p.coeff o * |(parts o i).coeff k - (parts o j).coeff k| := by
      refine sum_le_sum ?_
      intro k _
      simp only [mixture, Row.avg, ← sum_sub_distrib]
      refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
      intro o ho
      rw [← mul_sub, abs_mul, abs_of_nonneg (p.nonneg o ho)]
    _ ≤ _ := by
      rw [sum_comm, ← Row.avg_mul]
      refine sum_le_sum ?_
      intro o ho
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (p.nonneg o ho)
      cases h : separated o with
      | false => simp [h, he o ho h]
      | true =>
        have hsum := sum_le_sum (s := V) (fun k (_ : k ∈ V) ↦
          abs_sub ((parts o i).coeff k) ((parts o j).coeff k))
        rw [sum_add_distrib] at hsum
        have hpos (l : α) : ∑ k ∈ V, |(parts o l).coeff k| = 1 := by
          rw [← (parts o l).total]
          exact sum_congr rfl (fun k hk ↦ abs_of_nonneg ((parts o l).nonneg k hk))
        rw [hpos, hpos] at hsum
        simpa only [h, ↓reduceIte, mul_one, one_add_one_eq_two] using hsum

/-- The parts are represented by a label-to-block map. The map is required
to be constant within a block. Its values outside `V` are irrelevant. -/
structure Blocks (V : Finset α) where
  part : α → Finset α
  nonempty : ∀ i, (part i).Nonempty
  subset : ∀ i, part i ⊆ V
  self : ∀ i ∈ V, i ∈ part i
  same : ∀ i ∈ V, ∀ j ∈ part i, part j = part i

namespace Blocks

variable (b : Blocks V)

/-- Each row averages uniformly within its own block. -/
def row (i : α) : Row V where
  coeff j := if j ∈ b.part i then ((b.part i).card : ℝ)⁻¹ else 0
  nonneg j _ := by
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  total := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (b.subset i), sum_const,
      nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast card_ne_zero.mpr (b.nonempty i)

theorem symmetric (i : α) (hi : i ∈ V) (j : α) (hj : j ∈ V) :
    (b.row i).coeff j = (b.row j).coeff i := by
  by_cases h : j ∈ b.part i
  · simp only [row, b.same i hi j h, h, b.self i hi, ↓reduceIte]
  have h' : i ∉ b.part j := fun he ↦ h (by rw [b.same j hj i he]; exact b.self j hj)
  simp [row, h, h']

theorem same_row {i j : α} (h : b.part i = b.part j) : b.row i = b.row j := by
  simp only [row, h]

end Blocks

/-- A finite random partition with uniformly small blocks yields a stochastic
matrix with a pointwise squared-norm bound on every bit vector satisfying the
hard matching hypothesis. The separation bound is used only for smoothness. -/
theorem partition_centering (b : Ω → Blocks V) (d : α → α → ℝ) (r : ℝ)
    (hd : ∀ o ∈ T, ∀ i ∈ V, ∀ j ∈ (b o).part i, d i j ≤ r) :
    let P := mixture p (fun o ↦ (b o).row)
    (∀ i j, (∑ k ∈ V, |(P i).coeff k - (P j).coeff k|) ≤
      2 * p.avg (fun o ↦ if (b o).part i ≠ (b o).part j then 1 else 0)) ∧
    (∀ (X : Finset α) (K : ℝ), (∀ k,
      HasMatching (fun i j ↦ d i j ≤ r ∧ bit X i ≠ bit X j) V k → (k : ℝ) ≤ K) →
      ∑ i ∈ V, (bit X i - (P i).avg (bit X)) ^ 2 ≤ 4 * K) := by
  constructor
  · intro i j
    have h := mixture_distance p (fun o ↦ (b o).row) i j
      (fun o ↦ decide ((b o).part i ≠ (b o).part j))
      (fun o _ he ↦ (b o).same_row (by simpa using he))
    simpa only [decide_eq_true_eq] using h
  · intro X K hm
    have hcol := mixture_column p (fun o ↦ (b o).row) (fun o _ ↦ (b o).symmetric)
    have hs := mixture_support p (fun o ↦ (b o).row) d r (by
      intro o ho i hi j _ hlt
      have hn : j ∉ (b o).part i := fun hj ↦ (not_le.mpr hlt) (hd o ho i hi j hj)
      simp [Blocks.row, hn])
    refine (centered_norm _ X d r (fun j hj ↦ (hcol j hj).le) zero_le_one hs hm).trans_eq ?_
    ring

end SFM.Centering

end

