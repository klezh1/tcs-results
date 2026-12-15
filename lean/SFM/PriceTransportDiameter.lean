module

public import SFM.PriceTransportBins
public import Mathlib.Data.Fintype.Perm

/-!
# Bounding the expected measured widths by the transport diameter

The greedy vectors from a decreasing and an increasing order of one
field certify every one of its threshold cuts. The finite common
phase then converts the expected sum of the measured widths into one
linear test against the difference of those same two vectors.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset SlabSlack Widths SignBase Greedy Competitor Transport
open scoped Classical
noncomputable section

variable {T : Type*} [Fintype T]

abbrev Rank (T : Type*) [Fintype T] := T ≃ Fin (Fintype.card T)

variable [DecidableEq T] (D : T → T → ℝ) (f : Finset T → ℝ)

def diff (p q : Rank T) (i : T) :=
  greedyOn p.toEmbedding f univ i - greedyOn q.toEmbedding f univ i

theorem diff_total (p q : Rank T) : ∑ i, diff f p q i = 0 := by
  simp only [diff, sum_sub_distrib, sum_greedyOn, sub_self]

def diameter :=
  (univ : Finset (Rank T × Rank T)).sup'
    ⟨(Fintype.equivFin _, Fintype.equivFin _), mem_univ _⟩
    (fun z => W D (diff f z.1 z.2))

theorem le_diameter (p q : Rank T) : W D (diff f p q) ≤ diameter D f :=
  le_sup' (fun z : Rank T × Rank T => W D (diff f z.1 z.2)) (mem_univ (p,q))

theorem diameter_attained : ∃ p q, diameter D f = W D (diff f p q) := by
  obtain ⟨⟨p,q⟩,_,h⟩ := exists_mem_eq_sup'
    (show (univ : Finset (Rank T × Rank T)).Nonempty from
      ⟨(Fintype.equivFin _, Fintype.equivFin _), mem_univ _⟩)
    (fun z : Rank T × Rank T => W D (diff f z.1 z.2))
  exact ⟨p,q,h⟩

theorem diameter_nonneg (hD : ∀ i j, 0 ≤ D i j) : 0 ≤ diameter D f := by
  obtain ⟨p,q,h⟩ := diameter_attained D f
  rw [h]
  exact W_nonneg hD (diff_total f p q)

/-- One pair of genuine greedy vectors serves all threshold masks. -/
theorem cuts (y : T → ℝ) :
    ∃ p q : Rank T, ∀ t : ℝ, cutWidth f (upperSet y t) =
      ∑ i ∈ upperSet y t, diff f p q i := by
  obtain ⟨p,hp⟩ := exists_sorted y
  obtain ⟨q,hq⟩ := exists_sorted (fun i => -y i)
  refine ⟨p,q, fun t => ?_⟩
  have hup : ∀ i ∈ upperSet y t, ∀ j, p.toEmbedding j < p.toEmbedding i → j ∈ upperSet y t :=
    fun i hi j hj => (mem_upperSet _ _ _).mpr (((mem_upperSet _ _ _).mp hi).trans (hp j i hj))
  have hlo : ∀ i ∈ (upperSet y t)ᶜ, ∀ j, q.toEmbedding j < q.toEmbedding i → j ∈ (upperSet y t)ᶜ := by
    intro i hi j hj
    rw [mem_compl, mem_upperSet, not_le] at hi ⊢
    exact (neg_le_neg_iff.mp (hq j i hj)).trans_lt hi
  have hq' := sum_add_sum_compl (upperSet y t) (greedyOn q.toEmbedding f univ)
  rw [greedyOn_prefix _ _ hlo, sum_greedyOn] at hq'
  simp only [diff, sum_sub_distrib, greedyOn_prefix _ _ hup, cutWidth]
  linarith only [hq']

namespace Bins
variable {J : Type*} [Fintype J] (y : J → T → ℝ) (B : ℕ)

omit [DecidableEq T] in
/-- No independence is needed. All threshold bins can share a phase
across all fields and all metric scales. -/
theorem integral (a : J) (hy : ∀ i, 0 ≤ y a i ∧ y a i ≤ B) (v : T → ℝ) :
    (lottery y B).mean (fun t =>
      ∑ j ∈ range B, ∑ i ∈ upperSet (y a) ((j : ℝ) + t), v i) =
      ∑ i, y a i * v i := by
  have h (t : ℝ) :
      (∑ j ∈ range B, ∑ i ∈ upperSet (y a) ((j : ℝ) + t), v i) =
      ∑ i, (∑ j ∈ range B, step (y a i) j t) * v i := by
    simp only [upperSet, sum_filter, step, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
  simp_rw [h]
  unfold Law.mean
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simpa only [Law.mean, sum_mul, mul_assoc] using
    congrArg (· * v i) (lottery_count y B a i (hy i))

theorem cost (a : J) (hy : ∀ i, 0 ≤ y a i ∧ y a i ≤ B)
    (hD : ∀ i j, 0 ≤ D i j) {H : ℝ} (hh : 0 ≤ H)
    (hl : ∀ i j, H * |y a i - y a j| ≤ B * D i j) :
    (lottery y B).mean (fun t =>
      ∑ j ∈ range B, H * cutWidth f (upperSet (y a) ((j : ℝ) + t))) ≤ B * diameter D f := by
  obtain ⟨p,q,h⟩ := cuts f (y a)
  have h₁ : ∀ t, (∑ j ∈ range B, H * cutWidth f (upperSet (y a) ((j : ℝ) + t))) =
      H * ∑ j ∈ range B, ∑ i ∈ upperSet (y a) ((j : ℝ) + t), diff f p q i := by
    intro t
    simp_rw [h, mul_sum]
  simp_rw [h₁]
  have h₂ (g : ℝ → ℝ) : (lottery y B).mean (fun t => H * g t) = H * (lottery y B).mean g := by
    unfold Law.mean
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [h₂, integral y B a hy (diff f p q), mul_sum]
  have hm : ∀ i j, |H * y a i - H * y a j| ≤ B * D i j := by
    intro i j
    rw [← mul_sub, abs_mul, abs_of_nonneg hh]
    exact hl i j
  simp_rw [← mul_assoc]
  exact (dot_le_mul_W (u := fun i => H * y a i) hD (diff_total f p q)
    (Nat.cast_nonneg B) hm).trans (mul_le_mul_of_nonneg_left (le_diameter D f p q)
      (Nat.cast_nonneg B))

end Bins
end
end SFM.PriceTransport
