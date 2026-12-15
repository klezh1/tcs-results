module

public import SFM.PriceTransportMaskFamily

/-!
# Exact charge for sorting inside a score tie

At a tie we use the original threshold masks and their complements
to control all signature cuts, via CountSort.signature_bound. The
integral of the symmetric width over these thresholds is exactly twice
the sum of the centered signed widths in the tie minor.
-/

@[expose] public section
namespace SFM.PriceTransport.Mesh
open Finset SlabSlack LiveProgress Widths Lovasz SignBase Greedy Competitor
open scoped Classical
noncomputable section

variable {ι β A Z : Type*}

def reverse [LinearOrder β] (r : ι ↪ β) : ι ↪ βᵒᵈ :=
  ⟨fun i => OrderDual.toDual (r i), fun _ _ e => r.injective e⟩

variable [Fintype ι] [DecidableEq ι] {f : Finset ι → ℝ}

theorem greedy_cut (f : Finset ι → ℝ) [LinearOrder β] (r : ι ↪ β) (i : ι) :
    greedyOn r (cutWidth f) univ i =
      greedyOn r f univ i - greedyOn (reverse r) f univ i := by
  let P := univ.filter (fun j => r j < r i)
  let Q := univ.filter (fun j => reverse r j < reverse r i)
  have he : Pᶜ = insert i Q := by
    ext j
    simp only [P,Q,mem_compl,mem_filter,mem_univ,true_and,mem_insert,not_lt]
    change r i ≤ r j ↔ j = i ∨ r i < r j
    rw [le_iff_eq_or_lt, r.injective.eq_iff]
    exact or_congr eq_comm Iff.rfl
  have he' : (insert i P)ᶜ = Q := by
    ext j
    simp only [P,Q,mem_compl,mem_filter,mem_univ,true_and,mem_insert,not_or,not_lt]
    change (j ≠ i ∧ r i ≤ r j) ↔ r i < r j
    exact ⟨fun h => lt_of_le_of_ne h.2 (fun e => h.1 (r.injective e.symm)),
      fun h => ⟨fun e => h.ne (congrArg r e.symm),h.le⟩⟩
  change cutWidth f (insert i P) - cutWidth f P =
    (f (insert i P) - f P) - (f (insert i Q) - f Q)
  rw [cutWidth, cutWidth, he, he']
  ring

theorem cut_empty (f : Finset ι → ℝ) : cutWidth f ∅ = 0 := by
  rw [cutWidth, compl_empty]
  ring

theorem cut_full (f : Finset ι → ℝ) : cutWidth f univ = 0 := by
  rw [cutWidth, compl_univ]
  ring

theorem cut_extension (he : f ∅ = 0) (y : ι → ℝ) :
    lovasz (cutWidth f) y = lovasz f y + lovasz f (-y) := by
  obtain ⟨r,hr⟩ := exists_sorted y
  have hn : ∀ i j, reverse r.toEmbedding i < reverse r.toEmbedding j → (-y) j ≤ (-y) i :=
    fun i j h => neg_le_neg (hr j i h)
  rw [greedyOn_attains r.toEmbedding (cut_empty f) y hr,
    greedyOn_attains r.toEmbedding he y hr, greedyOn_attains _ he _ hn, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [greedy_cut, Pi.neg_apply]
  ring

theorem cut_tie {q : ι → ℝ} {c : ℝ} (hq : ∀ i, q i = c)
    (he : f ∅ = 0) (z : ι → ℝ) :
    lovasz (cutWidth f) (q+z) = centeredWidth f q z := by
  have hp : q + z = fun i => z i + c := funext fun i => by simp [hq, add_comm]
  have hn : q - z = fun i => (-z) i + c := funext fun i => by simp [hq, sub_eq_add_neg,add_comm]
  have hq' : lovasz f q = c * f univ := by
    obtain ⟨r,hr⟩ := exists_sorted q
    rw [greedyOn_attains r.toEmbedding he _ hr]
    simp only [hq, ← mul_sum, sum_greedyOn, he, sub_zero]
  rw [centeredWidth, hp, hn, translate (cut_empty f), cut_full, translate he,
    translate he, hq', cut_extension he]
  ring

variable {μ : SlabSlack.Law ℝ} {N n : ℕ}

theorem all_widths [Fintype A] (s : A → ι → ℝ)
    (h : ∀ a i, -2 ≤ s a i ∧ s a i ≤ 2) (p : Phases μ s N) (hn : n ≤ N) :
    scale n * μ.mean (fun t => ∑ j, cutWidth f (allMasks s n t j)) =
      ∑ a, lovasz (cutWidth f) (s a) := by
  simp only [Fintype.sum_prod_type, allMasks]
  rw [expected]
  refine sum_congr rfl fun a _ => ?_
  exact scaled (by norm_num : (0 : ℝ) < 4) (pow_pos (by decide) _) (3/2) (s a) p.range
    (fun i => (norm_bound (h a i)).2) (p.exact n hn a) (cut_empty f) (cut_full f)

theorem tie_widths [Fintype Z] (q : ι → ℝ) (z : Z → ι → ℝ) {c : ℝ} (hq : ∀ i, q i = c)
    (h : ∀ a i, -2 ≤ score z q a i ∧ score z q a i ≤ 2)
    (p : Phases μ (score z q) N) (hn : n ≤ N) (he : f ∅ = 0) :
    scale n * μ.mean (fun t => ∑ j, cutWidth f (allMasks (score z q) n t j)) =
      2 * ∑ k, centeredWidth f q (z k) := by
  have hz : lovasz (cutWidth f) q = 0 := by
    simpa only [add_zero,width_zero] using cut_tie hq he 0
  rw [all_widths _ h p hn, Fintype.sum_option, score, hz, zero_add,
    Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [score,score,sub_eq_add_neg,cut_tie hq he,cut_tie hq he,width_even,two_mul]

end
end SFM.PriceTransport.Mesh
