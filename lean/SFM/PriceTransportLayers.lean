module

public import SFM.PriceTransportMesh
public import SFM.PriceTransportPaired

/-!
# Price losses from shifted thresholds

The moment identity for mesh keys evaluates the expected sum of all
threshold charges exactly. It applies to any table vanishing at the
empty and full sets. The residual and the symmetric width are the
two cases needed for the absolute order sampler.
-/

@[expose] public section
namespace SFM.PriceTransport.Mesh
open Finset SlabSlack Widths Greedy SignBase Lovasz Competitor
open scoped Classical
noncomputable section

variable {T : Type*} [Fintype T] {μ : SlabSlack.Law ℝ} {K : ℕ}

def masks (y : T → ℝ) (K : ℕ) (t : ℝ) (j : Fin (2*K)) :=
  univ.filter fun i => j.val < key (y i) t K

@[simp] theorem mem_masks (y : T → ℝ) (K : ℕ) (t : ℝ) (j : Fin (2*K)) (i : T) :
    i ∈ masks y K t j ↔ j.val < key (y i) t K := by simp [masks]

variable [DecidableEq T]

theorem count_masks (y : T → ℝ) (K : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (i : T) (hy : y i ≤ 2) :
    CountSort.count (masks y K t) i = key (y i) t K := by
  have he := key_sum (K := K) hy ht
  rw [← Fin.sum_univ_eq_sum_range (fun j => if j < key (y i) t K then (1 : ℝ) else 0),
    sum_boole] at he
  unfold CountSort.count
  simp only [mem_masks]
  exact_mod_cast he.symm

omit [DecidableEq T] in
theorem mask_iff (y : T → ℝ) (K : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {i j : T} (hi : y i ≤ 2) (hj : y j ≤ 2) :
    (∀ k, i ∈ masks y K t k ↔ j ∈ masks y K t k) ↔ key (y i) t K = key (y j) t K := by
  constructor
  · intro h
    rw [← count_masks y K ht i hi, ← count_masks y K ht j hj]
    unfold CountSort.count
    simp_rw [h]
  · exact fun h k => by simp [h]

variable {f : Finset T → ℝ}

theorem pointwise (y : T → ℝ) (K : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hy : ∀ i, y i ≤ 2) (he : f ∅ = 0) {β : Type*} [LinearOrder β] (r : T ↪ β)
    (hs : ∀ i j, r i < r j → y j ≤ y i) :
    (∑ j, f (masks y K t j)) = ∑ i, key (y i) t K * greedyOn r f univ i := by
  have hz : CountSort.energy (masks y K t) f (greedyOn r f univ) = 0 := by
    apply sum_eq_zero
    intro j _
    have hp : ∀ i ∈ masks y K t j, ∀ k, r k < r i → k ∈ masks y K t j := by
      intro i hi k hk
      rw [mem_masks] at hi ⊢
      exact hi.trans_le (key_mono (hs k i hk) _ _)
    rw [Widths.residual, greedyOn_prefix r f hp, he, sub_zero, sub_self]
  rw [CountSort.energy_eq, sub_eq_zero] at hz
  refine hz.trans (sum_congr rfl fun i _ => ?_)
  rw [count_masks y K ht i (hy i)]

theorem integral (y : T → ℝ) (ht : ∀ t ∈ μ.support, 0 < t ∧ t ≤ 1)
    (hy : ∀ i, y i ≤ 2) (hm : ∀ i, Exact μ (y i) K) (he : f ∅ = 0) (hu : f univ = 0) :
    μ.mean (fun t => ∑ j, f (masks y K t j)) = K * lovasz f y := by
  obtain ⟨r,hr⟩ := exists_sorted y
  let g := greedyOn r.toEmbedding f univ
  calc
    _ = ∑ t ∈ μ.support, μ.prob t * ∑ i, key (y i) t K * g i := by
      exact sum_congr rfl fun t h =>
        congrArg (μ.prob t * ·) (pointwise y K (ht t h).1.le hy he r.toEmbedding hr)
    _ = ∑ i, (K*y i - offset K) * g i := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simpa only [Law.mean, sum_mul, mul_assoc] using congrArg (· * g i) (hm i).moment
    _ = _ := by
      rw [greedyOn_attains r.toEmbedding he y hr]
      simp only [g, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum,
        sum_greedyOn, he, hu, sub_zero, mul_zero]

def normalize (H b : ℝ) (s : T → ℝ) (i : T) := (H⁻¹ • s) i + b

theorem scaled {H : ℝ} (hh : 0 < H) (hk : 0 < K) (b : ℝ) (s : T → ℝ)
    (ht : ∀ t ∈ μ.support, 0 < t ∧ t ≤ 1)
    (hy : ∀ i, normalize H b s i ≤ 2)
    (hm : ∀ i, Exact μ (normalize H b s i) K) (he : f ∅ = 0) (hu : f univ = 0) :
    H / K * μ.mean (fun t => ∑ j, f (masks (normalize H b s) K t j)) = lovasz f s := by
  have hk' : (0 : ℝ) < K := by exact_mod_cast hk
  rw [integral _ ht hy hm he hu]
  unfold normalize
  rw [translate he, hu, mul_zero, add_zero, nonneg_smul he s (inv_nonneg.mpr hh.le)]
  field_simp

theorem residual_integral {H : ℝ} (hh : 0 < H) (hk : 0 < K) (b : ℝ) (s : T → ℝ)
    (ht : ∀ t ∈ μ.support, 0 < t ∧ t ≤ 1)
    (hy : ∀ i, normalize H b s i ≤ 2)
    (hm : ∀ i, Exact μ (normalize H b s i) K) (he : f ∅ = 0)
    {g : T → ℝ} (hg : IsBase f g) :
    H / K * μ.mean (fun t => CountSort.energy (masks (normalize H b s) K t) f g) =
      Transport.loss f s g := by
  rw [Transport.loss, ← lovasz_residual]
  exact scaled hh hk b s ht hy hm (by simp [Widths.residual,he]) (residual_univ hg)

theorem signed_energy {H : ℝ} (hh : 0 < H) (hk : 0 < K) (b : ℝ) (q z : T → ℝ)
    (ht : ∀ t ∈ μ.support, 0 < t ∧ t ≤ 1)
    (hy : ∀ i, normalize H b (q+z) i ≤ 2 ∧ normalize H b (q-z) i ≤ 2)
    (hm : ∀ i, Exact μ (normalize H b (q+z) i) K ∧ Exact μ (normalize H b (q-z) i) K)
    (he : f ∅ = 0) {g : T → ℝ} (hg : IsBase f g) (hgq : lovasz f q = ∑ i, q i * g i) :
    H / K * μ.mean (fun t =>
      CountSort.energy (masks (normalize H b (q+z)) K t) f g +
      CountSort.energy (masks (normalize H b (q-z)) K t) f g) = centeredWidth f q z := by
  have hp := residual_integral hh hk b (q+z) ht (fun i => (hy i).1) (fun i => (hm i).1) he hg
  have hn := residual_integral hh hk b (q-z) ht (fun i => (hy i).2) (fun i => (hm i).2) he hg
  unfold Law.mean at *
  simp only [mul_add, sum_add_distrib, hp, hn]
  simp only [Transport.loss, centeredWidth, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul,
    sum_add_distrib, sum_sub_distrib, hgq]
  ring

end
end SFM.PriceTransport.Mesh
