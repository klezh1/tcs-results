module

public import SFM.RestrictionAuditLocal
public import SFM.FilterSample
import Mathlib.Data.Fin.Embedding

/-!
# One padded ground set for all of the birth slab tests

Unused labels do not affect the minimum. The comparison is on the
original, unnormalized table. A surviving slab can use the birth test
even after identifications elsewhere, provided its current prefix and
partial selections have the same physical addresses.
-/

@[expose] public section
namespace SFM.RestrictionAudit

open Finset Slab SignBase FilterTail
open scoped Classical
noncomputable section

variable {α β ι σ γ δ : Type} [Fintype α] [Fintype β]

def pad (e : β ↪ δ) : Labels β δ := fun x => .inr (e x)

theorem expand_pad (e : β ↪ δ) (S : Finset β) :
    expand (pad e) (S.map e) = S := by
  ext i
  simp [pad, selected]

theorem padding [Fintype δ] (ρ : Labels α β) (e : β ↪ δ)
    (f : Finset α → ℝ) :
    minValue (f ∘ expand (compose ρ (pad e))) = minValue (f ∘ expand ρ) := by
  apply le_antisymm
  · obtain ⟨S, he⟩ := exists_minValue (f ∘ expand ρ)
    rw [he]
    simpa only [Function.comp_apply, expand_compose, expand_pad] using
      minValue_le (f ∘ expand (compose ρ (pad e))) (S.map e)
  · obtain ⟨T, he⟩ := exists_minValue (f ∘ expand (compose ρ (pad e)))
    rw [he, Function.comp_apply, expand_compose]
    exact minValue_le (f ∘ expand ρ) (expand (pad e) T)

variable {m : ℕ} [DecidableEq β]

def slot (C : Finset β) (hc : C.card ≤ m) : C ↪ Fin m :=
  (Fintype.equivFin C).toEmbedding.trans (Fin.castLEEmb (by simpa using hc))

def padded (ρ : Labels α β) (P C : Finset β) (hc : C.card ≤ m) : Labels α (Fin m) :=
  compose (compose ρ (slice P C)) (pad (slot C hc))

theorem padded_address (ρ : Labels α β) (P C : Finset β) (hc : C.card ≤ m)
    {S : Finset β} (hs : S ⊆ C) :
    ∃ T : Finset (Fin m), expand (padded ρ P C hc) T = expand ρ (P ∪ S) := by
  obtain ⟨U, rfl⟩ := represented hs
  exact ⟨U.map (slot C hc), by rw [padded, expand_compose, expand_pad, expand_compose,
    expand_slice]⟩

theorem padded_value (ρ : Labels α β) (P C : Finset β) (hc : C.card ≤ m)
    (f : Finset α → ℝ) :
    minValue (f ∘ expand (padded ρ P C hc)) =
      lower (fun U => f (expand ρ (P ∪ U))) C := by
  rw [padded, padding, slice_value]

variable [Fintype ι] [DecidableEq ι] (ρ : Labels α β) (D : Layout β ι σ)
  (hm : ∀ s, (D.region s).card ≤ m)

def birthLabels (s : σ) := padded ρ (D.start s) (D.region s) (hm s)

theorem birth_value (f : Finset α → ℝ) (s : σ) :
    values (birthLabels ρ D hm) f s =
      lower (fun U => f (expand ρ (D.start s ∪ U))) (D.region s) :=
  padded_value ρ _ _ (hm s) f

theorem birth_improves (f : Finset α → ℝ) (s : σ) (Z : Finset α) :
    values (birthLabels ρ D hm) f s < f Z ↔
      ∃ U ⊆ D.region s, f (expand ρ (D.start s ∪ U)) < f Z := by
  rw [birth_value, ← slice_value]
  exact slice_improves _ _ _ _ _

variable [DecidableEq α] [Fintype σ] [LinearOrder γ] (r : β ↪ γ)
  {f : Finset α → ℝ} {X : Finset β} {Z : Finset α} {L : σ → ℝ}
  {h : List (Finset α)}

theorem low_birth (a : Readings D ρ f X Z L h) :
    (a.visit r).low = below (values (birthLabels ρ D hm) f) (f Z) := by
  ext s
  rw [a.low_iff r, below, mem_filter, and_iff_right (mem_univ s), birth_improves]

variable {D ρ} {σ₀ : Type} [Fintype σ₀] (a : Readings D ρ f X Z L h)
  (old : σ₀ → Labels α (Fin m)) (ι₀ : σ ↪ σ₀)

/-- This condition is purely about the original addresses. It makes no
claim about oracle values, low sets or the selected minimizer. -/
def Preserved (ρ : Labels α β) (D : Layout β ι σ) : Prop :=
  ∀ s, ∀ S ⊆ D.region s, ∃ T, expand (old (ι₀ s)) T = expand ρ (D.start s ∪ S)

theorem still_low (hp : Preserved old ι₀ ρ D) {U : Finset α} (hu : U ∈ h) {s : σ}
    (hs : s ∈ (a.visit r).low) : ι₀ s ∈ below (values old f) (f U) := by
  obtain ⟨S, hs, he⟩ := (a.low_iff r s).mp hs
  obtain ⟨T, ht⟩ := hp s S hs
  refine mem_filter.mpr ⟨mem_univ _, (minValue_le _ T).trans_lt ?_⟩
  rw [Function.comp_apply, ht]
  exact he.trans_le (a.best _ hu)

theorem still_few (hp : Preserved old ι₀ ρ D) {U : Finset α} (hu : U ∈ h) :
    (a.visit r).low.card ≤ (below (values old f) (f U)).card := by
  rw [← card_map ι₀]
  apply card_le_card
  intro j hj
  obtain ⟨s, hs, rfl⟩ := mem_map.mp hj
  exact still_low r a old ι₀ hp hu hs

theorem still_retained (hp : Preserved old ι₀ ρ D) {U : Finset α} (hu : U ∈ h)
    (hgood : ∀ s, ι₀ s ∈ below (values old f) (f U) → ∀ i ∈ D.region s,
      Posterior.bit X i = Posterior.bit X (D.rep i)) :
    (a.visit r).Retained :=
  fun s hs => hgood s (still_low r a old ι₀ hp hu hs)

end
end SFM.RestrictionAudit
