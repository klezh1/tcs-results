module

public import SFM.InternalPricePrograms
public import SFM.InternalPriceSwap
public import SFM.RestrictionAuditSlab

/-!
# Measuring one endpoint of an atom swap

The prices on the two copies of the atom have different true prefixes.
Each reading uses the lifted tie order on the same ground set. Extending
the resulting price by zero preserves support and makes the endpoint
law independent of how local coordinates are numbered.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels Transfer FiniteMenu Slab RestrictionAudit
open scoped Classical
noncomputable section

variable {Q α β γ : Type} {G : Finset (Form Q)}

/-- The two readings whose difference is the price mass of each endpoint. -/
structure Endpoint (G : Finset (Form Q)) (β : Type) where
  early : β → ↥G
  late : β → ↥G

namespace Endpoint
variable (u : Endpoint G β) {h l : List Q}

def forms (i : β) : Form Q := minus (u.early i).val (u.late i).val

def Ready (h : List Q) := ∀ i, (u.forms i).Supported h

theorem Ready.mono {u : Endpoint G β} (hu : u.Ready h)
    (hl : ∀ q ∈ h, q ∈ l) : u.Ready l :=
  fun i => support_mono (hu i) hl

end Endpoint

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [LinearOrder γ]
  (ρ : Labels α β) (r : β ↪ γ) {F : Finset (Form (Finset α))}

theorem measuredAtom (P C : Finset β) (hf : Local.family α ↥C ⊆ F)
    (hz : FiniteMenu.const 0 ∈ F) :
    ∃ t : Local.Tree F (β → ↥F) (SignOracle.budget C.card + 1),
      ∀ (x : Finset α → ℝ) (h : List (Finset α)), IsSubmodular x →
        let z := SignOracle.finish (observe F) x h t
        ∀ i, (z.2 i).val.Supported z.1 ∧
          (z.2 i).val.eval x = onAtom r (RestrictionAudit.table ρ x) P C i := by
  obtain ⟨p, hp⟩ := atom_prices ρ r P C hf
  let pad (v : ↥C → ↥F) (i : β) : F := if hi : i ∈ C then v ⟨i, hi⟩ else ⟨_, hz⟩
  refine ⟨mapLeaves pad p, fun x h hx => ?_⟩
  dsimp only
  rw [finish_map]
  intro i
  by_cases hi : i ∈ C
  · simpa only [pad, hi, ↓reduceDIte, onAtom] using hp x h hx ⟨i, hi⟩
  · simp only [pad, hi, ↓reduceDIte, onAtom]
    exact ⟨const_supported _, by simp⟩

abbrev oneDepth (C : Finset β) := SignOracle.budget C.card + 1 + (SignOracle.budget C.card + 1)

theorem measuredEndpoint (P C B : Finset β) (hf : Local.family α ↥C ⊆ F)
    (hz : FiniteMenu.const 0 ∈ F) :
    ∃ t : Local.Tree F (Endpoint F β) (oneDepth C),
      ∀ (x : Finset α → ℝ) (h : List (Finset α)), IsSubmodular x →
        let z := SignOracle.finish (observe F) x h t
        z.2.Ready z.1 ∧ ∀ i, (z.2.forms i).eval x =
          increase r (RestrictionAudit.table ρ x) P C B i := by
  obtain ⟨a, ha⟩ := measuredAtom ρ r P C hf hz
  obtain ⟨b, hb⟩ := measuredAtom ρ r (P ∪ B) C hf hz
  obtain ⟨t, ht⟩ := FilterTail.finish_then (observe F) a (fun u => mapLeaves (Endpoint.mk u) b)
  refine ⟨t, fun x h hx => ?_⟩
  let l := (SignOracle.finish (observe F) x h a).1
  have ha' := ha x h hx
  have hb' := hb x l hx
  have hfinish := ht x h
  dsimp only at hfinish ⊢
  rw [hfinish, finish_map]
  constructor
  · exact fun i => minus_supported
      (support_mono (ha' i).1 (finish_contains (observe F) x l b)) (hb' i).1
  · intro i
    rw [Endpoint.forms, eval_minus, increase]
    exact congrArg₂ (· - ·) (ha' i).2 (hb' i).2

end
end SFM.InternalPrice
