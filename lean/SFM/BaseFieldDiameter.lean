module

public import SFM.PriceTransportCount
public import SFM.PriceTransportDiameter
public import SFM.Transport
import Mathlib.Tactic.Positivity

/-!
# Transport diameter controlled by two constant-count runs

A feature is the sum of any subfamily of the masks. At center zero
its width is at most the total mask residual at a suitable base.
When the entire family has two counts, changing base can enlarge that
total by at most the count gap times the width between the two runs.
The transport comparison at center zero then applies on the actual
tile quotient without a lifting of maximizing orders.
-/

@[expose] public section
namespace SFM.CountSort
open Finset SignBase Greedy Widths Competitor PriceTransport
noncomputable section

variable {α ι κ : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
  {f : Finset α → ℝ} (M : ι → Finset α)

/-- Counts can use any subfamily, including a singleton mask distinguishing
the two runs. -/
def feature (S : Finset ι) (i : α) : ℝ :=
  ∑ m ∈ S, if i ∈ M m then 1 else 0

omit [Fintype α] [Fintype ι] in
theorem feature_count (S : Finset ι) (i : α) :
    feature M S i = ((S.filter fun m ↦ i ∈ M m).card : ℝ) :=
  sum_boole _ _

omit [Fintype ι] in
theorem feature_dot (S : Finset ι) (x : α → ℝ) :
    ∑ i, feature M S i * x i = ∑ m ∈ S, ∑ i ∈ M m, x i := by
  simp only [feature,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

private theorem at_zero (he : f ∅ = 0) : lovasz f 0 = 0 := by
  have h := greedyOn_attains (Fintype.equivFin α).toEmbedding he 0
    (fun _ _ _ ↦ le_rfl)
  simpa using h

/-- The masks in the feature need not be nested. -/
theorem feature_bound (hf : IsSubmodular f) (he : f ∅ = 0) (S : Finset ι)
    {u : ℝ} (hu : 0 ≤ u) :
    ∃ z, IsBase f z ∧ centeredWidth f 0 (fun i ↦ u * feature M S i) ≤ u * energy M f z := by
  let v (i : α) := u * feature M S i
  obtain ⟨p,hp⟩ := exists_sorted v
  obtain ⟨q,hq⟩ := exists_sorted (-v)
  let x := greedyOn p.toEmbedding f univ
  let z := greedyOn q.toEmbedding f univ
  have hx := isBase_greedyOn p.toEmbedding hf he
  have hz := isBase_greedyOn q.toEmbedding hf he
  refine ⟨z,hz,?_⟩
  have hs : ∑ i, feature M S i * x i - ∑ i, feature M S i * z i ≤ energy M f z := by
    rw [feature_dot,feature_dot,← sum_sub_distrib]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun m ↦ residual f z (M m))
      (subset_univ S) (fun m _ _ ↦ residual_nonneg hz _))
    exact sum_le_sum fun m _ ↦ sub_le_sub (hx.1 _) le_rfl
  have hp' : lovasz f v = u * ∑ i, feature M S i * x i := by
    rw [greedyOn_attains p.toEmbedding he v hp, mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have hq' : lovasz f (-v) = -(u * ∑ i, feature M S i * z i) := by
    rw [greedyOn_attains q.toEmbedding he (-v) hq, mul_sum,← sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ by simp only [Pi.neg_apply,v,neg_mul,mul_assoc]; rfl
  change centeredWidth f 0 v ≤ _
  rw [centeredWidth,zero_add,zero_sub,hp',hq',at_zero he,mul_zero,sub_zero,
    ← sub_eq_add_neg,← mul_sub]
  exact mul_le_mul_of_nonneg_left hs hu

omit [Fintype ι] in
theorem base_gap {y z : α → ℝ} (he : f ∅ = 0) (hy : IsBase f y) (hz : IsBase f z)
    (G : Finset α) : |∑ i ∈ G, y i - ∑ i ∈ G, z i| ≤ cutWidth f G := by
  have hx := sum_add_sum_compl G y
  have hw := sum_add_sum_compl G z
  rw [hy.2] at hx
  rw [hz.2] at hw
  rw [cutWidth,he,abs_le]
  constructor <;> linarith only [hx,hw,hy.1 G,hy.1 Gᶜ,hz.1 G,hz.1 Gᶜ]

/-- In a pair of runs changing the base moves the mask energy by at most
the width between the runs times the count difference. -/
theorem pair_energy {y z : α → ℝ} (he : f ∅ = 0) (hy : IsBase f y) (hz : IsBase f z)
    (G : Finset α) {a b : ℝ} (hc : ∀ i, (count M i : ℝ) = if i ∈ G then a else b) :
    energy M f z ≤ energy M f y + |a-b| * cutWidth f G := by
  have repr (x : α → ℝ) (hx : IsBase f x) :
      ∑ i, (count M i : ℝ) * x i = b * f univ + (a-b) * ∑ i ∈ G, x i := by
    calc
      _ = ∑ i, (b * x i + (a-b) * (if i ∈ G then x i else 0)) := by
        refine sum_congr rfl ?_
        intro i _
        rw [hc]
        split <;> ring
      _ = _ := by
        rw [sum_add_distrib,← mul_sum,← mul_sum,hx.2,←sum_filter,filter_mem_eq_inter,univ_inter]
  have ha := mul_le_mul_of_nonneg_left (base_gap he hy hz G) (abs_nonneg (a-b))
  rw [← abs_mul] at ha
  rw [energy_eq, energy_eq, repr z hz,repr y hy]
  linarith only [(abs_le.mp ha).2]

variable [Fintype κ] [Nonempty κ]

/-- The finite-dimensional transport comparison on the tile quotient.
The metric multiplier C and the fields can be chosen independently
of the function. -/
theorem pair_diameter (hf : IsSubmodular f) (he : f ∅ = 0)
    {y : α → ℝ} (hy : IsBase f y)
    (G : Finset α) {a b : ℝ} (hc : ∀ i, (count M i : ℝ) = if i ∈ G then a else b)
    (S : κ → Finset ι) {u C : ℝ} (hu : 0 ≤ u) (hC : 1 ≤ C)
    {D : α → α → ℝ} (hd : ∀ i j, 0 ≤ D i j)
    (hdom : ∀ i j, D i j ≤ C * u * univ.sup' univ_nonempty
        (fun l ↦ |feature M (S l) i - feature M (S l) j|)) :
    diameter D f ≤ 128 * C * (Fintype.card κ : ℝ)^4 * u *
      (energy M f y + |a-b| * cutWidth f G) := by
  classical
  let E := energy M f y + |a-b| * cutWidth f G
  let N : ℝ := Fintype.card κ
  let β := 128 * C * N^3
  let v (l : κ) (i : α) := u * feature M (S l) i
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0 < β := by unfold β; positivity
  have hv (l : κ) : centeredWidth f 0 (v l) ≤ u * E := by
    obtain ⟨z,hz,hs⟩ := feature_bound M hf he (S l) hu
    exact hs.trans (mul_le_mul_of_nonneg_left (pair_energy M he hy hz G hc) hu)
  have hsum : ∑ l, centeredWidth f 0 (v l) ≤ N * (u * E) :=
    (sum_le_sum (s := univ) (fun l _ ↦ hv l)).trans_eq (by
      rw [sum_const,card_univ,nsmul_eq_mul])
  obtain ⟨p,q,hpq⟩ := diameter_attained D f
  have hh (i j : α) : D i j ≤ C * univ.sup' univ_nonempty
      (fun l ↦ |v l i - v l j|) := by
    obtain ⟨l,hl,heq⟩ := exists_mem_eq_sup' univ_nonempty
      (fun l ↦ |feature M (S l) i - feature M (S l) j|)
    refine (hdom i j).trans ?_
    rw [heq,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hC])
    exact le_trans (show u * |feature M (S l) i - feature M (S l) j| ≤ |v l i - v l j| by
      rw [show v l i - v l j = u * (feature M (S l) i - feature M (S l) j) by
        exact (mul_sub _ _ _).symm, abs_mul, abs_of_nonneg hu])
      (le_sup' (fun l ↦ |v l i - v l j|) hl)
  have hq : lovasz f 0 = ∑ i, (0 : α → ℝ) i * greedyOn q.toEmbedding f univ i := by
    simp [at_zero he]
  have h := Transport.test hf he (isBase_greedyOn q.toEmbedding hf he) hq
    (isBase_greedyOn p.toEmbedding hf he) v hd hC hh (inv_pos.mpr hb).le le_rfl
  simp only [Transport.loss, at_zero he, Pi.zero_apply, zero_mul, sum_const_zero,
    sub_zero, add_zero] at h
  rw [hpq]
  have hk : β⁻¹ * Transport.W D (diff f p q) ≤ N * (u * E) := h.trans hsum
  rw [inv_mul_le_iff₀ hb] at hk
  refine hk.trans_eq ?_
  change 128 * C * N^3 * (N * (u * E)) = 128 * C * N^4 * u * E
  ring

end
end SFM.CountSort
