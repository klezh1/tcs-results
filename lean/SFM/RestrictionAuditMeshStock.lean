module

public import SFM.RestrictionAuditMarkStock

/-!
# Finite catalogue of multiscale routed price measurements

Only the maps to the next scale and the selected scalar samplers enter
the route draw. All the real parameters of the partitions disappear.
-/

@[expose] public section
namespace SFM.RestrictionAudit.MarkStock
open Finset MeasuredSample PriceTransport
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype ι] (C : Finset (MarkAtom α ι))

def routes (N B : ℕ) : Finset (PairDraw (Table α) (Option ι)) :=
  univ.image fun z : (Fin (N+1) → ι → Option ι) × (Fin (N+1) → ↥C) =>
    Route.draw z.1 (fun j => (z.2 j).val.1) (fun j => (z.2 j).val.2)
      (PriceTransport.Mesh.radius B)

def stock (m b : ℕ) : Finset (PairDraw (Table α) (Option ι)) :=
  (range (m+1)).biUnion fun N => (range (b+1)).biUnion (routes C N)

variable {N B m b : ℕ} {M : Fin (N+1) → Table α → ℝ}
  {v : Fin (N+1) → Goal α (Bucket.Mark ι)}

theorem route_mem (hN : N ≤ m) (hB : B ≤ b) (h : ∀ j, (M j,v j) ∈ C)
    (p : Fin (N+1) → ι → Option ι) :
    Route.draw p M v (PriceTransport.Mesh.radius B) ∈ stock C m b := by
  refine mem_biUnion.mpr ⟨N,mem_range.mpr (Nat.lt_succ_of_le hN),?_⟩
  refine mem_biUnion.mpr ⟨B,mem_range.mpr (Nat.lt_succ_of_le hB),?_⟩
  exact mem_image.mpr ⟨(p,fun j => ⟨(M j,v j), h j⟩),mem_univ _,rfl⟩

theorem absolute_mem {A β : Type} [LinearOrder β] (e : ι ↪ β) (ρ : ι → ℝ)
    (s : A → ι → ℝ) (t : ℝ) (hN : N ≤ m) (hB : B ≤ b) (h : ∀ j, (M j,v j) ∈ C) :
    PriceTransport.Mesh.absolute e ρ s t M v B ∈ stock C m b :=
  route_mem C hN hB h (PriceTransport.Mesh.parents e ρ s t)

end
end SFM.RestrictionAudit.MarkStock
