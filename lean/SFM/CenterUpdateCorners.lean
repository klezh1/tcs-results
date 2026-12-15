module

public import SFM.CenterUpdateCuts

/-!
# Reusing measurements at birth

Every current whole-atom cut of a surviving slab has exactly the same
four original query addresses as a birth cut, and conversely. The same
identity holds for every partial selection of individual labels. The
latter implication includes arbitrary pinning outside the tested slab.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection
open Finset Budget RestrictionAudit Slab SlabLocal
open scoped Classical
noncomputable section

variable {L Ω γ : Type*} [Fintype L] [Fintype Ω] [Fintype γ] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m} (J : Projection W g) (ρ : Labels γ (Fin m))

theorem partial_address (z : W.current.Survivor) {S : Finset (Fin g.size)}
    (hs : S ⊆ J.active.layout.region z) :
    expand (compose ρ g.labels) (J.active.layout.start z ∪ S) =
      expand ρ (J.old.layout.start (back W z) ∪ S.image g.rep) := by
  rw [expand_compose,J.expand_partial z S hs]

theorem corners : Corners ρ J.old.layout (back W) (compose ρ g.labels) J.active.layout := by
  constructor
  · intro z
    rw [expand_compose,J.expand_start]
  · intro z
    rw [J.partial_address ρ z Subset.rfl,J.region]
  · intro z S T h
    have hw : S ∪ T = J.active.layout.region z := h.whole
    exact ⟨_,_,J.cut_to_birth h,J.partial_address ρ z (subset_union_left.trans hw.le),
      J.partial_address ρ z (subset_union_right.trans hw.le)⟩
  · intro z S₀ T₀ h
    obtain ⟨S,T,hh,rfl,rfl⟩ := J.cut_to_live h
    have hw : S ∪ T = J.active.layout.region z := hh.whole
    exact ⟨S,T,hh,J.partial_address ρ z (subset_union_left.trans hw.le),
      J.partial_address ρ z (subset_union_right.trans hw.le)⟩

theorem birth_size (z : E.initial.Survivor) :
    ((J.old.layout.region z).card : ℝ) ≤ s.p 32000 := by
  rw [J.old.layout_region]
  exact J.old.region_bound z

theorem live_size (z : W.current.Survivor) :
    (J.active.layout.region z).card = (J.old.layout.region (back W z)).card := by
  rw [← J.region,card_image_of_injective _ g.rep_injective]

theorem calibrated [DecidableEq γ] {f : Finset γ → ℝ} {L₀ : E.initial.Survivor → ℝ}
    (h : SlabLocal.Valid ρ J.old.layout f L₀) :
    SlabLocal.Valid (compose ρ g.labels) J.active.layout f (L₀ ∘ back W) :=
  (J.corners ρ).preserve h

section Padded

variable {L' Ω' γ' : Type} [Fintype L'] [Fintype Ω'] [Fintype γ']
    {E' : Host.Epoch s n (Index m) L' Ω'} {R' T' : E'.Row}
    {W' : E'.Watch R' T' Z} (J' : Projection W' g) (ρ' : Labels γ' (Fin m))

theorem preserved {N : ℕ} (hsize : ∀ z, (J'.old.layout.region z).card ≤ N) :
    Preserved (birthLabels ρ' J'.old.layout hsize) (back W')
      (compose ρ' g.labels) J'.active.layout := by
  intro z S hs
  rw [J'.partial_address ρ' z hs]
  apply padded_address
  rw [← J'.region]
  exact image_mono g.rep hs

end Padded

end
end SFM.CenterUpdate.Host.Epoch.Projection
