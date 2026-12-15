module

public import SFM.InternalPriceInstallLookup
public import SFM.BaseFieldDesign

/-!
# One phase per installed anchor

A comparison inherits the phase of the canonical source multiset, even
if the actual two endpoint orders were chosen later. Every design whose
anchors belong to the installation uses this one lookup.
-/

@[expose] public section
namespace SFM.InternalPrice.Install.Lookup
open Finset FiniteMenu FiniteMenu.Catalogue BaseField
open scoped Classical
noncomputable section

variable {n : ℕ} {α ι : Type} [DecidableEq α]
    {A : ι → Finset α} {proj : Finset α → Addr n}
    {l : List (Addr n)} {a : List (Instruction α ι)}
    (T : Lookup A proj a l)

def canonical : Lookup A proj a l where
  phase := stored T.phase
  legal I h := T.legal I.anchor (by rwa [I.anchor_anchor])
  paid I h := by
    have ht := T.paid I.anchor (by rwa [I.anchor_anchor])
    rw [Instruction.physical,I.anchor_reads] at ht
    exact ht

variable {B Z : Type} [Fintype B] [DecidableEq B] [Fintype Z]
    {R : Scene α ι B Z} {u : List ι} (S : R.Design u)

theorem supports (h : S.acts ⊆ a) : S.supports T.phase := by
  intro I hI
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
  exact T.legal J.anchor (by rw [J.anchor_anchor]; exact h (List.mem_map_of_mem hJ))

theorem good (f : Finset α → ℝ) (h : S.acts ⊆ a)
    (ht : ∀ I : Instruction α ι, I.anchor ∈ a → I.cost R.atom f (T.phase I) ≤ I.target R.atom f) :
    S.good f T.phase := by
  intro I hI
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
  exact ht J.anchor (by rw [J.anchor_anchor]; exact h (List.mem_map_of_mem hJ))

end
end SFM.InternalPrice.Install.Lookup
