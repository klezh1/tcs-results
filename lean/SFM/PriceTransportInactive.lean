module

public import SFM.PriceTransportEnergy
public import SFM.BucketAccuracy

/-!
# Absolute sampling after an inactive prefix

Use the same full set of tile labels after contracting the inactive
prefix. Every inactive tile now has zero marginal, and each active tile
has the target price. No active-subtype search or summation of queried
prices is needed.
-/

@[expose] public section
namespace SFM.CountSort
open Finset SignBase Bucket Competitor SampleGrid.Program
noncomputable section

variable {α β : Type*} [LinearOrder β] [DecidableEq α]
  {f : Finset α → ℝ} (U : Finset α)

/-- Each evaluation only needs a union query and the shared offset. -/
def suffix (f : Finset α → ℝ) (S : Finset α) := f (U ∪ S) - f U

@[simp] theorem suffix_empty (f : Finset α → ℝ) : suffix U f ∅ = 0 := by simp [suffix]

theorem suffix_submodular (hf : IsSubmodular f) : IsSubmodular (suffix U f) := by
  intro S T
  have hu : U ∪ (S ∪ T) = (U ∪ S) ∪ (U ∪ T) := by
    ext i
    simp only [mem_union]
    tauto
  unfold suffix
  rw [hu, union_inter_distrib_left]
  linarith only [hf (U ∪ S) (U ∪ T)]

variable [Fintype α]

theorem suffix_width (hf : IsSubmodular f) (S : Finset α) :
    cutWidth (suffix U f) S ≤ cutWidth f (S \ U) := by
  have h := hf U (S \ U)
  have hu : U ∪ (S \ U) = U ∪ S := by
    ext i
    simp only [mem_union,mem_sdiff]
    tauto
  have hc : (S \ U)ᶜ = U ∪ Sᶜ := by
    ext i
    simp only [mem_compl,mem_sdiff,mem_union]
    tauto
  rw [hu,disjoint_iff_inter_eq_empty.mp disjoint_sdiff] at h
  rw [cutWidth,cutWidth,hc,suffix_empty]
  simp only [suffix,union_eq_right.mpr (subset_univ U)]
  linarith only [h]

theorem suffix_max (hf : IsSubmodular f) : maxWidth (suffix U f) ≤ maxWidth f := by
  obtain ⟨S,hs⟩ := maxWidth_attained (suffix U f)
  rw [← hs]
  exact (suffix_width U hf S).trans (le_sup' (cutWidth f) (mem_univ _))

/-- The original tie rule is kept among the active tiles. -/
def activePrice (r : α ↪ β) (f : Finset α → ℝ) (i : α) :=
  if i ∈ U then 0 else greedyOn (promote r U) f univ i

theorem suffix_price (r : α ↪ β) (f : Finset α → ℝ) :
    greedyOn r (suffix U f) univ = activePrice U r f := by
  ext i
  have hu : U ∪ insert i (prior r i) = insert i (U ∪ prior r i) := by
    ext j
    simp only [mem_union,mem_insert]
    tauto
  change suffix U f (insert i (prior r i)) - suffix U f (prior r i) = _
  rw [activePrice,suffix,suffix,hu]
  split
  · rename_i hi
    rw [insert_eq_of_mem (mem_union_left _ hi),sub_self]
  · rename_i hi
    have hp : prior (promote r U) i = U ∪ prior r i := by
      ext j
      by_cases hj : j ∈ U <;> simp [promote_lt,hi,hj]
    change _ = f (insert i (prior (promote r U) i)) - f (prior (promote r U) i)
    rw [hp]
    ring

theorem active_norm (r : α ↪ β) (f : Finset α → ℝ) :
    ∑ i, |activePrice U r f i| = ∑ i ∈ Uᶜ, |greedyOn (promote r U) f univ i| := by
  have hu : Uᶜ = univ.filter fun i ↦ i ∉ U := by ext i; simp
  rw [hu, sum_filter]
  refine sum_congr rfl ?_
  intro i _
  by_cases hi : i ∈ U <;> simp [activePrice,hi]

/-- The norm on the right is over active tiles only, in an arbitrary
reference base. The inactive norm does not enter this bound. -/
theorem suffix_cap (r : α ↪ β) (hf : IsSubmodular f) (he : f ∅ = 0)
    {y : α → ℝ} (hy : IsBase f y) :
    benchmark r (suffix U f) ≤ (∑ i ∈ Uᶜ, |y i|) + 4 * maxWidth f := by
  let z := greedyOn (promote r U) f univ
  have hz := isBase_greedyOn (promote r U) hf he
  have hv : Valid f y (maxWidth f) := ⟨hf,he,hy,width_le he⟩
  have hd : ∑ i ∈ Uᶜ, |z i - y i| ≤ 2 * maxWidth f :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ Uᶜ) (fun i _ _ ↦ abs_nonneg _)).trans
      (hv.distance hz hy)
  have ht := sum_le_sum (s := Uᶜ) (fun i _ ↦ abs_sub_abs_le_abs_sub (z i) (y i))
  rw [sum_sub_distrib] at ht
  rw [benchmark,budget,suffix_price,active_norm]
  change (∑ i ∈ Uᶜ, |z i|) + 2 * maxWidth (suffix U f) ≤ _
  linarith only [ht,hd,suffix_max U hf]

/-- The existing pilot now draws in the full dimension, but targets
exactly the active coordinates. The benchmark is bounded by suffix_cap.
The call count here counts evaluations of the normalized suffix table. -/
theorem active_pilot (r : α ↪ β) (hf : IsSubmodular f)
    {n : ℕ} {C : ℝ} (hn : 0 < n) (hN : Fintype.card α ≤ n) (hC : 0 < C) :
    let H := suffix U f
    let L := Nat.clog 2 (2 * n)
    let k := ⌈(L : ℝ) * C⌉₊
    let J := ⌈(C + 5) * (L : ℝ)⌉₊
    Calls ((2 * k + 1) * (2048 * L ^ 2 + 64) + (12 * L + 14 + J * (4 + 4 * L)))
      (pilot r L 16 k J) ∧
    Every H (signedOutput (activePrice U r f) L J) (pilot r L 16 k J) ∧
    mean H (outside (benchmark r H) (limit L (benchmark r H))) (calibrate α L 16 k) ≤
      (n : ℝ) ^ (-C) ∧
    ∀ M, benchmark r H ≤ M →
      (∑ i, |outputMean (tieRank r) H L J M i - activePrice U r f i|) ≤ (n : ℝ) ^ (-C) * M := by
  have h := pilot_absolute r (suffix_submodular U hf) (suffix_empty U f) hn hN hC
  rw [suffix_price] at h
  exact h

end
end SFM.CountSort
