module

public import SFM.FiniteMenuStockSize

/-!
# Coupling finite calibration instructions

Each distinct instruction gets one word per batch. Repeated occurrences
can reuse it. The product draw occupies one public letter and the
marginal calculation remains valid for signed objectives. An alarm is
bounded by a sum without assuming independence of the bad events.
-/

@[expose] public section
namespace SFM.FiniteMenu
open Finset Parameters SlabSlack
open scoped Classical
noncomputable section

namespace Joint
variable {I X : Type*} [Fintype I] (μ : I → Law X)

def product : Law (I → X) where
  support := Fintype.piFinset fun i => (μ i).support
  prob t := ∏ i, (μ i).prob (t i)
  nonneg t ht := prod_nonneg fun i _ => (μ i).nonneg _ (Fintype.mem_piFinset.mp ht i)
  mass := by
    rw [← Finset.prod_univ_sum (fun i => (μ i).support) (fun i => (μ i).prob)]
    simp only [Law.mass,prod_const_one]

theorem supported {t : I → X} (ht : t ∈ (product μ).support) (i : I) :
    t i ∈ (μ i).support := Fintype.mem_piFinset.mp ht i

theorem marginal (i : I) (g : X → ℝ) :
    (product μ).mean (fun t => g (t i)) = (μ i).mean g := by
  let v (j : I) (x : X) := (μ j).prob x * (if i = j then g x else 1)
  have he (t : I → X) : ∏ j, v j (t j) = (product μ).prob t * g (t i) := by
    unfold v
    rw [prod_mul_distrib,prod_ite_eq univ i (fun j => g (t j)),ite_eq_left (mem_univ i)]
    rfl
  have hc (j : I) :
      ∑ x ∈ (μ j).support, v j x = if i = j then (μ i).mean g else 1 := by
    by_cases h : i = j
    · subst j
      simp [v,Law.mean]
    · simp only [v,ite_eq_right h,mul_one,Law.mass]
  unfold Law.mean
  simp_rw [← he]
  rw [product,← Finset.prod_univ_sum (fun i => (μ i).support) v]
  simp only [hc,prod_ite_eq,mem_univ,ite_true]
  rfl

theorem card {b : ℕ} (h : ∀ i, (μ i).support.card ≤ b) :
    (product μ).support.card ≤ b ^ Fintype.card I := by
  rw [product,Fintype.card_piFinset]
  exact (Finset.prod_le_prod (fun i _ => h i)).trans_eq (by rw [prod_const,card_univ])

theorem alarm (event : I → X → Prop) (e : I → ℝ)
    (he : ∀ i, (μ i).mean (fun x => if event i x then 1 else 0) ≤ e i) :
    (product μ).mean (fun t => if ∃ i, event i (t i) then 1 else 0) ≤ ∑ i, e i := by
  have hle (t : I → X) :
      (if ∃ i, event i (t i) then (1:ℝ) else 0) ≤
        ∑ i, if event i (t i) then (1:ℝ) else 0 := by
    have hn (i : I) (_ : i ∈ (univ : Finset I)) :
        (0:ℝ) ≤ if event i (t i) then 1 else 0 := by split <;> simp
    split
    · next h =>
      obtain ⟨i,hi⟩ := h
      simpa only [ite_eq_left hi] using single_le_sum hn (mem_univ i)
    · exact sum_nonneg hn
  calc
    _ ≤ (product μ).mean (fun t => ∑ i, if event i (t i) then 1 else 0) :=
      sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hle t) ((product μ).nonneg _ ht)
    _ = ∑ i, (product μ).mean (fun t => if event i (t i) then 1 else 0) := by
      unfold Law.mean
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ _ := sum_le_sum fun i _ =>
      (marginal μ i (fun x => if event i x then 1 else 0)).trans_le (he i)

end Joint

namespace Parameters

def capacity (n : ℕ) := ((n^64) ^ (repeats n+1)) ^ (n^50)

end Parameters

namespace Global
variable {n : ℕ} (P : Global n)

def spacious : Global n := { P with limit := max P.limit (capacity n) }

theorem enough : capacity n ≤ P.spacious.bound :=
  (le_max_right _ _).trans P.spacious.limit_le

theorem packet_card {I X : Type*} [Fintype I] (hn : 0 < n) (μ : I → Law X)
    (hc : capacity n ≤ P.bound) (hi : Fintype.card I ≤ n^50)
    (hx : ∀ i, (μ i).support.card ≤ (n^64)^(repeats n+1)) :
    (Joint.product μ).support.card ≤ P.letters := by
  have hb : 0 < (n^64)^(repeats n+1) := by positivity
  exact (Joint.card μ hx).trans ((Nat.pow_le_pow_right hb hi).trans
    (hc.trans (P.ordinary_letters hn)))

end Global
end
end SFM.FiniteMenu
