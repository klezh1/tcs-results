module

public import SFM.RestrictionAuditPadding

/-!
# Persistence of a slab estimate after changes of labels

Preserving all individual partial sets in one direction suffices for
the minimum. The width estimate uses whole atoms, and in both directions.
It is enough for the physical four-corner addresses to agree.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Slab Interleave RestrictionAudit
open scoped Classical
noncomputable section

variable {γ α₀ α ι₀ ι σ₀ σ : Type*}
  [Fintype γ] [Fintype α₀] [Fintype α] [Fintype ι₀] [Fintype ι]
  [DecidableEq γ] [DecidableEq α₀] [DecidableEq α] [DecidableEq ι₀] [DecidableEq ι]

structure Corners (ρ₀ : Labels γ α₀) (D₀ : Layout α₀ ι₀ σ₀) (back : σ ↪ σ₀)
    (ρ : Labels γ α) (D : Layout α ι σ) : Prop where
  start : ∀ z, expand ρ (D.start z) = expand ρ₀ (D₀.start (back z))
  finish : ∀ z, expand ρ (D.start z ∪ D.region z) =
    expand ρ₀ (D₀.start (back z) ∪ D₀.region (back z))
  to_birth : ∀ z S T, Cut D.A (D.atoms z) S T →
    ∃ S₀ T₀, Cut D₀.A (D₀.atoms (back z)) S₀ T₀ ∧
      expand ρ (D.start z ∪ S) = expand ρ₀ (D₀.start (back z) ∪ S₀) ∧
      expand ρ (D.start z ∪ T) = expand ρ₀ (D₀.start (back z) ∪ T₀)
  to_live : ∀ z S₀ T₀, Cut D₀.A (D₀.atoms (back z)) S₀ T₀ →
    ∃ S T, Cut D.A (D.atoms z) S T ∧
      expand ρ (D.start z ∪ S) = expand ρ₀ (D₀.start (back z) ∪ S₀) ∧
      expand ρ (D.start z ∪ T) = expand ρ₀ (D₀.start (back z) ∪ T₀)

structure Valid (ρ : Labels γ α) (D : Layout α ι σ) (f : Finset γ → ℝ)
    (L : σ → ℝ) : Prop where
  upper : ∀ z, WidthLe D.A (RestrictionAudit.table ρ f) (D.start z) (D.atoms z) (L z)
  lower : ∀ z, ∃ S T, Cut D.A (D.atoms z) S T ∧
    L z ≤ 4 * mass (RestrictionAudit.table ρ f) (D.start z) S T

variable {ρ₀ : Labels γ α₀} {D₀ : Layout α₀ ι₀ σ₀} {back : σ ↪ σ₀}
  {ρ : Labels γ α} {D : Layout α ι σ} {f : Finset γ → ℝ} {L : σ₀ → ℝ}

omit [DecidableEq γ] in
theorem cut_mass (ρ : Labels γ α) (D : Layout α ι σ) (f : Finset γ → ℝ)
    {z : σ} {S T : Finset α} (h : Cut D.A (D.atoms z) S T) :
    mass (RestrictionAudit.table ρ f) (D.start z) S T =
      f (expand ρ (D.start z ∪ S)) + f (expand ρ (D.start z ∪ T)) -
      f (expand ρ (D.start z)) - f (expand ρ (D.start z ∪ D.region z)) := by
  rw [mass,union_assoc,h.whole]
  simp only [RestrictionAudit.table,Layout.region]
  ring

namespace Corners
variable (P : Corners ρ₀ D₀ back ρ D)

omit [DecidableEq γ] in
include P in
theorem mass_eq {z : σ} {S T : Finset α} {S₀ T₀ : Finset α₀}
    (h : Cut D.A (D.atoms z) S T) (h₀ : Cut D₀.A (D₀.atoms (back z)) S₀ T₀)
    (hs : expand ρ (D.start z ∪ S) = expand ρ₀ (D₀.start (back z) ∪ S₀))
    (ht : expand ρ (D.start z ∪ T) = expand ρ₀ (D₀.start (back z) ∪ T₀)) :
    mass (RestrictionAudit.table ρ f) (D.start z) S T =
      mass (RestrictionAudit.table ρ₀ f) (D₀.start (back z)) S₀ T₀ := by
  rw [cut_mass ρ D f h, cut_mass ρ₀ D₀ f h₀,hs,ht,P.start,P.finish]

omit [DecidableEq γ] in
include P in
theorem preserve (H : Valid ρ₀ D₀ f L) : Valid ρ D f (L ∘ back) := by
  constructor
  · intro z S T h
    obtain ⟨S₀,T₀,h₀,hs,ht⟩ := P.to_birth z S T h
    rw [P.mass_eq h h₀ hs ht]
    exact H.upper _ _ _ h₀
  · intro z
    obtain ⟨S₀,T₀,h₀,hm⟩ := H.lower (back z)
    obtain ⟨S,T,h,hs,ht⟩ := P.to_live z S₀ T₀ h₀
    exact ⟨S,T,h,by rw [P.mass_eq h h₀ hs ht]; exact hm⟩

end Corners
end
end SFM.SlabLocal
