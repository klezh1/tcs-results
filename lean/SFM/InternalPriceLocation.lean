module

public import SFM.InternalPriceAtom

/-!
# Four local sign bases at a selected location

The saved readings of the first endpoint remain supported throughout
the second. Depth is at most 144 m^4 for atoms of size at most m, where
m is any positive integer. Empty atoms are permitted.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels Transfer FiniteMenu Slab RestrictionAudit
open scoped Classical
noncomputable section

variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [LinearOrder γ] (ρ : Labels α β) (r : β ↪ γ) {F : Finset (Form (Finset α))}

namespace Site
variable (q : Site β)

abbrev depth := oneDepth q.A + oneDepth q.B

omit [Fintype β] in
theorem depth_le {m : ℕ} (hm : 1 ≤ m) (ha : q.A.card ≤ m) (hb : q.B.card ≤ m) :
    q.depth ≤ 144 * m ^ 4 := by
  have he (a : ℕ) (h : a ≤ m) : SignOracle.budget a + 1 ≤ 36 * m ^ 4 := by
    apply le_trans _ (priceCost_atom hm)
    unfold SignOracle.budget
    gcongr
  unfold depth oneDepth
  have := he _ ha
  have := he _ hb
  omega

theorem read (ha : Local.family α ↥q.A ⊆ F) (hb : Local.family α ↥q.B ⊆ F)
    (hz : FiniteMenu.const 0 ∈ F) :
    ∃ t : Local.Tree F (Endpoint F β × Endpoint F β) q.depth,
      ∀ (x : Finset α → ℝ) (h : List (Finset α)), IsSubmodular x →
        let z := SignOracle.finish (observe F) x h t
        z.2.1.Ready z.1 ∧ z.2.2.Ready z.1 ∧
        (∀ i, (z.2.1.forms i).eval x = q.gain r (RestrictionAudit.table ρ x) i) ∧
        (∀ i, (z.2.2.forms i).eval x = q.loss r (RestrictionAudit.table ρ x) i) := by
  obtain ⟨a, ha'⟩ := measuredEndpoint ρ r q.P q.B q.A hb hz
  obtain ⟨b, hb'⟩ := measuredEndpoint ρ r q.P q.A q.B ha hz
  obtain ⟨t, ht⟩ := FilterTail.finish_then (observe F) a (fun u => mapLeaves (Prod.mk u) b)
  refine ⟨t, fun x h hx => ?_⟩
  let l := (SignOracle.finish (observe F) x h a).1
  have hs := ha' x h hx
  have hu := hb' x l hx
  have he := ht x h
  dsimp only at he ⊢
  rw [he, finish_map]
  exact ⟨hs.1.mono (finish_contains (observe F) x l b), hu.1, hs.2, hu.2⟩

end Site
end
end SFM.InternalPrice
