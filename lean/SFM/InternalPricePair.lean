module

public import SFM.InternalPricePrograms

/-!
# Joint lottery for two price differences

Given two supported collections of nonnegative affine prices of equal
total mass, draw both endpoints with independent ratio coins. The joint
law uses the product of normalized masses and fills missing mass with a
single null outcome. In particular it is defined for null swaps.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels Transfer FiniteMenu FiniteMenu.Simulation MeasuredSample
open scoped Classical
noncomputable section

variable {Q K : Type} [Fintype K] {F : Finset (Form Q)} {h : List Q}
  (a b : K → Form Q) (ha : masses a ⊆ F) (hb : masses b ⊆ F)
  (ua : ∀ i, (a i).Supported h) (ub : ∀ i, (b i).Supported h)

def partner : (l : Log (menu F)) → Option K →
    Tree (menu F) (Option (K × K)) (addresses h l) 0 (Fintype.card K) :=
  fun l z => match z with
  | none => .output none
  | some i => report (Option.map (fun j => (i, j)))
      (FiniteMenu.sample b F hb fun j => support_mono (ub j) (fun _ hx => mem_addresses hx l))

def paired : Tree (menu F) (Option (K × K)) h 0 (Fintype.card K + Fintype.card K) :=
  MeasuredSample.bind (d := 0) (q := 0) (FiniteMenu.sample a F ha ua) (partner b hb ub)

theorem paired_payoff [Fintype Q] (x : Q → ℝ) (t : ℝ)
    (na : ∀ i, 0 ≤ (a i).eval x) (nb : ∀ i, 0 ≤ (b i).eval x)
    (sa : ∑ i, (a i).eval x = t) (sb : ∑ i, (b i).eval x = t)
    (w : Weights (K × K))
    (hw : ∀ z, w.mass z = (a z.1).eval x / t * ((b z.2).eval x / t))
    (g : Option (K × K) → ℝ) :
    payoff (menu F) x g (paired a b ha hb ua ub) = ∑ z, w.prob z * g z := by
  let v : Option K → ℝ
    | none => g none
    | some i => if 0 < t then (∑ j, (b j).eval x * g (some (i, j))) / t else g none
  have hp (l : Log (menu F)) (z : Option K) :
      payoff (menu F) x g (partner b hb ub l z) = v z := by
    cases z with
    | none => rfl
    | some i =>
      change payoff _ _ _ (report _ _) = _
      rw [payoff_report, sample_payoff b F hb _ x nb, sb]
      rfl
  unfold paired
  rw [payoff_bind _ x g _ _ v hp, sample_payoff a F ha ua x na, sa, Fintype.sum_option]
  simp only [Weights.prob, hw, Fintype.sum_prod_type]
  by_cases ht : 0 < t
  · have htot : (∑ i, ∑ j, (a i).eval x / t * ((b j).eval x / t)) = 1 := by
      simp only [← mul_sum, ← sum_div, sb, div_self ht.ne', mul_one, sa]
    simp only [ht, ↓reduceIte, htot, sub_self, zero_mul, zero_add, v]
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro i _
    rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div]
    apply sum_congr rfl
    intro j _
    ring
  · have hz := le_antisymm (le_of_not_gt ht) (sa ▸ sum_nonneg (fun i _ => na i) :
        0 ≤ t)
    simp [hz, v]

end
end SFM.InternalPrice
