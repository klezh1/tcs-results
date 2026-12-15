module

public import SFM.InternalPriceLocation
public import SFM.InternalPricePair

/-!
# Executable internal exchange at a location

The four paid readings produce both endpoint differences. The endpoint
lotteries run at the resulting history. Their joint law is that of the
actual lifted swap, including its null branch.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels Transfer FiniteMenu FiniteMenu.Simulation MeasuredSample
  Slab RestrictionAudit
open scoped Classical
noncomputable section

variable {Q α β γ : Type} [Fintype β] {F G : Finset (Form Q)}

def AllowsPairs (G F : Finset (Form Q)) (β : Type) [Fintype β] :=
  ∀ a : Endpoint G β, masses a.forms ⊆ F

def atLocation (hm : AllowsPairs G F β)
    (l : List Q) (_ : Menu.Signs ↥F) (u : Endpoint G β × Endpoint G β) :
    Tree (menu F) (Option (β × β)) l 0 (Fintype.card β + Fintype.card β) :=
  if H : u.1.Ready l ∧ u.2.Ready l then
    paired _ _ (hm _) (hm _) H.1 H.2
  else .output none

variable [Fintype α] [DecidableEq α] [DecidableEq β] [LinearOrder γ]
  (ρ : Labels α β) (r : β ↪ γ) {F G : Finset (Form (Finset α))}

namespace Site

theorem policy (q : Site β) (hf : G ⊆ F) (hm : AllowsPairs G F β)
    (ha : Local.family α ↥q.A ⊆ G) (hb : Local.family α ↥q.B ⊆ G)
    (hz : FiniteMenu.const 0 ∈ G) :
    ∃ t : ∀ h : List (Finset α), Tree (menu F) (Option (β × β)) h
      (0 + 1 + q.depth) (Fintype.card β + Fintype.card β),
      ∀ (h : List (Finset α)) (x : Finset α → ℝ) (hx : IsSubmodular x)
        (g : Option (β × β) → ℝ),
        payoff (menu F) x g (t h) =
          ∑ z, (q.endpoints r (RestrictionAudit.table ρ x) (submodular ρ hx)).prob z * g z := by
  obtain ⟨p, hp⟩ := q.read ρ r ha hb hz
  refine ⟨fun _ => after hf ∅ (atLocation hm) p, ?_⟩
  intro h x hx g
  rw [payoff_after]
  let z := SignOracle.finish (observe G) x h p
  have htab := submodular ρ hx
  obtain ⟨sa, sb, ea, eb⟩ := hp x h hx
  have hs : z.2.1.Ready (∅ :: z.1) ∧ z.2.2.Ready (∅ :: z.1) :=
    ⟨sa.mono fun _ hi => List.mem_cons_of_mem _ hi, sb.mono fun _ hi => List.mem_cons_of_mem _ hi⟩
  dsimp only
  rw [atLocation, dite_eq_left hs]
  apply paired_payoff _ _ _ _ _ _ _ (q.amount (RestrictionAudit.table ρ x))
  · intro i
    rw [ea]
    exact q.gain_nn r htab i
  · intro i
    rw [eb]
    exact q.loss_nn r htab i
  · simp only [ea, q.gain_sum r htab]
  · simp only [eb, q.loss_sum r htab]
  · intro i
    rw [ea, eb]
    rfl

end Site
end
end SFM.InternalPrice
