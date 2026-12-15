module
public import SFM.RelativeGainDyadic
public import SFM.RestrictionAuditCorners
public import SFM.SparsePaid

/-!
# Physical masks for the sparse window lottery

A strip was paid on the atom quotient. Its four masks, lifted to the
physical table, are exactly the four corner addresses on the active
minor. Unoccupied rows need no such observation. One side is empty
there, and the affine form is identically zero before any evaluation.
-/

@[expose] public section
namespace SFM.RelativeGain.Masks
open Finset Interleave RestrictionAudit MeasuredSample
open scoped Classical
noncomputable section

variable {α ι γ : Type} [DecidableEq α] [DecidableEq ι]
    [Fintype α] [Fintype γ] [DecidableEq γ]
    (ρ : Labels γ α) (paid : List (Finset γ)) (A : ι → Finset α)

/-- A corner of the quotient table is an order on the physical table. -/
def project (S : Finset ι) := expand ρ (S.biUnion A)

theorem receipt {S T : Finset ι}
    (hp : Repair.four (project ρ A) S T ⊆ paid.toFinset) :
    Paid (available ρ paid) ((S ∩ T).biUnion A)
      ((T \ S).biUnion A) ((S \ T).biUnion A) := by
  have ha : S ∩ T ∪ (T \ S) = T := by
    ext i
    simp only [mem_sdiff,mem_union,mem_inter]
    tauto
  have hb : S ∩ T ∪ (S \ T) = S := by
    ext i
    simp only [mem_sdiff,mem_union,mem_inter]
    tauto
  have hc : T ∪ (S \ T) = S ∪ T := by
    ext i
    simp only [mem_sdiff,mem_union]
    tauto
  have hk {U : Finset ι} (hu : project ρ A U ∈ Repair.four (project ρ A) S T) :
      U.biUnion A ∈ available ρ paid :=
    (mem_available ρ _ _).mpr (List.mem_toFinset.mp (hp hu))
  constructor
  · exact hk (by simp [Repair.four])
  · rw [← union_biUnion,ha]
    exact hk (by simp [Repair.four])
  · rw [← union_biUnion,hb]
    exact hk (by simp [Repair.four])
  · rw [← union_biUnion,ha,← union_biUnion,hc]
    exact hk (by simp [Repair.four])

omit [Fintype α] in
theorem empty_left (P X : Finset α) (l : History α) :
    (rectangle P ∅ X).Supported l := by
  intro q _
  simp [rectangle,Kernels.Form.combine]

omit [Fintype α] in
theorem empty_right (P X : Finset α) (l : History α) :
    (rectangle P X ∅).Supported l := by
  intro q _
  simp [rectangle,Kernels.Form.combine, add_comm]
  ring

end
end SFM.RelativeGain.Masks

namespace SFM.Sparse.Parity.Plan
open Finset Interleave RestrictionAudit MeasuredSample LiveProgress RelativeGain
open scoped Classical
noncomputable section

variable {α ι σ β Ω γ : Type} [DecidableEq α] [DecidableEq ι]
  [Fintype α] [Fintype ι] [Fintype σ] [LinearOrder β] [Fintype γ] [DecidableEq γ]
  {D : Slab.Layout α ι σ} {ord : α ↪ β} {t : Slab.Scale ι}
  (A : LiveProgress.Frame D ord t Ω)
  {K m k : ℕ} {R : ℕ → ℝ} {h : ℕ → ℕ} {U : Finset ι} {φ : ℕ → ι → ℝ}
  {ζ δ : ℝ} {P : Plan D.q φ K m h R ζ U δ k}
  (Q : P.Decision A.ν.support (oracle A)) (i : Families K) (j : Rows m)
  (ρ : Labels γ α) (paid : List (Finset γ))

theorem absent (hj : j ∉ occupied U D.q (R i.1) m i.2) :
    moving A Q i j = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨x,hx⟩
  exact hj (mem_filter.mpr ⟨mem_univ _,x,P.occupied_left i j
    (List.get_mem _ (Q.ticket i j)) hx⟩)

theorem masks_paid {u v : List ι}
    (hu : u.toFinset = moving A Q i j) (hv : v.toFinset = fixed A Q i j)
    (hp : P.addresses i j (Masks.project ρ D.A) ⊆ paid.toFinset) :
    Paid (available ρ paid) ((windows A Q i).pre j) (cover D.A u) (cover D.A v) := by
  rw [cover_set,cover_set,hu,hv]
  let L := Repair.leftMask D.q (φ i.1) (P.strips i j) (Q.ticket i j)
  let T := Repair.rightMask D.q (φ i.1) (P.strips i j) (Q.ticket i j)
  have he : Repair.four (Masks.project ρ D.A) L T ⊆ paid.toFinset :=
    (subset_biUnion_of_mem (fun r => Repair.four (Masks.project ρ D.A)
      (Repair.leftMask D.q (φ i.1) (P.strips i j) r)
      (Repair.rightMask D.q (φ i.1) (P.strips i j) r))
        (mem_univ (Q.ticket i j))).trans hp
  exact Masks.receipt ρ paid D.A he

theorem rectangle_paid {u v : List ι}
    (hu : u.toFinset = moving A Q i j) (hv : v.toFinset = fixed A Q i j)
    (hp : j ∈ occupied U D.q (R i.1) m i.2 →
      P.addresses i j (Masks.project ρ D.A) ⊆ paid.toFinset) :
    let b := (windows A Q i).pre j
    let l := available ρ paid
    (rectangle b (cover D.A u) (cover D.A v)).Supported l ∧
      (rectangle b (cover D.A v) (cover D.A u)).Supported l := by
  by_cases hj : j ∈ occupied U D.q (R i.1) m i.2
  · have h := masks_paid A Q i j ρ paid hu hv (hp hj)
    exact ⟨h.supported, h.transpose.supported⟩
  · have he : cover D.A u = ∅ := by simp [cover_set,hu,absent A Q i j hj]
    rw [he]
    exact ⟨Masks.empty_left _ _ _, Masks.empty_right _ _ _⟩

end
end SFM.Sparse.Parity.Plan
