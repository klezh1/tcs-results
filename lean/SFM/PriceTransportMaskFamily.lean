module

public import SFM.PriceTransportPhase

/-!
# The complete mask family at a mesh

Include the plain score, whose residual vanishes at the prescribed
greedy order, along with both signs of every field. The count is the
sum of all slot keys. A membership signature determines the
representative, and the expected residual of one complete level
is exactly the sum of the prescribed centered widths.
-/

@[expose] public section
namespace SFM.PriceTransport.Mesh

open Finset SlabSlack LiveProgress Widths Transport
open scoped Classical
noncomputable section

variable {ι A β Z : Type*} [Fintype ι]

def allMasks (s : A → ι → ℝ) (n : ℕ) (t : ℝ) (a : A × Fin (2*2^n)) :=
  masks (normScore (s a.1)) (2^n) t a.2

variable {D : ι → ι → ℝ} {ρ : ι → ℝ} {s : A → ι → ℝ} {C L t : ℝ}
  (h : Geometry D ρ s C L) (ht : 0 ≤ t) (n : ℕ)

include h ht in
theorem Geometry.same {i j : ι} :
    (∀ a, i ∈ allMasks s n t a ↔ j ∈ allMasks s n t a) ↔
      signature s n t i = signature s n t j := by
  constructor
  · intro he
    funext a
    exact (mask_iff (normScore (s a)) _ ht (norm_bound (h.bound a i)).2
      (norm_bound (h.bound a j)).2).mp (fun k => he (a,k))
  · intro he a
    exact (mask_iff (normScore (s a.1)) _ ht (norm_bound (h.bound a.1 i)).2
      (norm_bound (h.bound a.1 j)).2).mpr (congrFun he a.1) a.2

include h ht in
theorem Geometry.same_rep [LinearOrder β] (e : ι ↪ β) {i j : ι}
    (hs : ∀ a, i ∈ allMasks s n t a ↔ j ∈ allMasks s n t a) :
    rep e ρ s n t i = rep e ρ s n t j :=
  owner_eq _ _ _ _ ((h.same ht n).mp hs)

variable [DecidableEq ι]

include h ht in
theorem Geometry.count [Fintype A] (i : ι) :
    CountSort.count (allMasks s n t) i = ∑ a, signature s n t i a := by
  calc
    _ = ∑ a, if i ∈ allMasks s n t a then (1 : ℕ) else 0 := by
      rw [sum_boole, Nat.cast_id]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_boole, Nat.cast_id]
      exact count_masks (normScore (s a)) _ ht i (norm_bound (h.bound a i)).2

variable {f : Finset ι → ℝ} {g : ι → ℝ} {μ : SlabSlack.Law ℝ} {N : ℕ}

theorem expected {B : Type*} [Fintype B] (μ : SlabSlack.Law ℝ) (r : ℝ) (v : ℝ → B → ℝ) :
    r * μ.mean (fun t => ∑ b, v t b) = ∑ b, r * μ.mean (fun t => v t b) := by
  simp only [Law.mean, mul_sum]
  rw [sum_comm]

theorem total_energy [Fintype A] (h : Geometry D ρ s C L)
    (p : Phases μ s N) (hn : n ≤ N) (he : f ∅ = 0) (hg : IsBase f g) :
    scale n * μ.mean (fun t => CountSort.energy (allMasks s n t) f g) =
      ∑ a, loss f (s a) g := by
  simp only [CountSort.energy, Fintype.sum_prod_type, allMasks]
  rw [expected]
  refine sum_congr rfl fun a _ => ?_
  exact residual_integral (by norm_num : (0 : ℝ) < 4) (pow_pos (by decide) _)
    (3/2) (s a) p.range (fun i => (norm_bound (h.bound a i)).2) (p.exact n hn a) he hg

variable [Fintype Z] (q : ι → ℝ) (z : Z → ι → ℝ)

omit [DecidableEq ι] in
theorem sum_loss (hq : lovasz f q = ∑ i, q i * g i) :
    (∑ a, loss f (score z q a) g) = ∑ k, centeredWidth f q (z k) := by
  rw [Fintype.sum_option, score, loss, hq, sub_self, zero_add,
    Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [score, loss, centeredWidth, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul,
    sum_add_distrib, sum_sub_distrib, hq]
  ring

theorem signed_sum (h : Geometry D ρ (score z q) C L)
    (p : Phases μ (score z q) N) (hn : n ≤ N)
    (he : f ∅ = 0) (hg : IsBase f g) (hq : lovasz f q = ∑ i, q i * g i) :
    scale n * μ.mean (fun t => CountSort.energy (allMasks (score z q) n t) f g) =
      ∑ k, centeredWidth f q (z k) :=
  (total_energy n h p hn he hg).trans (sum_loss q z hq)

end
end SFM.PriceTransport.Mesh
