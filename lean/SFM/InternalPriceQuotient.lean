module

public import SFM.InternalPricePadding

/-!
# Recovering the quotient coordinates from actual lifted prices

Including the cemetery coordinate here permits the exterior demand to
be handled by one identity. Its value is the same for every order of
the partition, so it cancels from the transport correction.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Slab SlabSlack Interleave InternalPrice PriceTransport Competitor
open scoped Classical
noncomputable section

variable {α ι β J : Type} [DecidableEq α] [DecidableEq ι] [LinearOrder β]
  (A : ι → Finset α) (r : α ↪ β) {f : Finset α → ℝ} {b : α → ℝ}
  {P : Finset α} {l : List ι}

theorem scan_lift_prices (hf : IsSubmodular f) (hl : l.Nodup)
    (h : IsLift A r f b P l) (z : ι → ℝ) :
    scan A (price A f z) P l = ∑ i ∈ l.toFinset, totals A b i * z i := by
  induction l generalizing P with
  | nil => simp [scan]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [IsLift] at h
    rw [List.toFinset_cons,sum_insert (mt List.mem_toFinset.mp hi),scan,ih hl h.2,
      price,totals,atomBase_total r hf _ _ h.1]

variable [Fintype α] [Fintype ι]

theorem lifted_coordinate (hf : IsSubmodular f) (hl : Partition A l)
    (h : IsLift A r f b ∅ l) (i : Option ι) :
    balanced (totals A b) i =
      Pass.coordinate A ∅ some f l i + if i = none then f ∅ - f univ else 0 := by
  have hall : l.toFinset = univ := by ext j; simp [hl.listed j]
  rw [Pass.coordinate,scan_lift_prices A r hf hl.nodup h,hall]
  cases i with
  | some j => simp [balanced]
  | none =>
    have he := lift_total A r hf (hl.pairwise A) h
    rw [hl.full,empty_union,hl.sum_atoms A b] at he
    simp [balanced,totals,he]

variable (μ : SlabSlack.Law J) (v : J → α → ℝ)

omit [DecidableEq α] [DecidableEq ι] [Fintype α] [Fintype ι] in
theorem mean_total (i : ι) :
    totals A (μ.vector v) i = μ.mean (fun a => totals A (v a) i) := by
  simp only [totals,SlabSlack.Law.vector,average,SlabSlack.Law.mean,mul_sum]
  rw [sum_comm]

omit [DecidableEq α] [DecidableEq ι] [Fintype α] in
theorem mean_balanced (i : Option ι) :
    balanced (totals A (μ.vector v)) i = μ.mean (fun a => balanced (totals A (v a)) i) := by
  cases i with
  | some j => exact mean_total A μ v j
  | none =>
    simp only [balanced,mean_total A μ v,SlabSlack.Law.mean,mul_neg,mul_sum,sum_neg_distrib]
    rw [sum_comm]

end
end SFM.BaseField
