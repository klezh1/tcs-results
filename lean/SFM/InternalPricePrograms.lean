module

public import SFM.InternalPriceMasses
public import SFM.FiniteMenuDecision

/-!
# Compiling local sign plans followed by a price lottery

A plan over a small menu is replayed in a larger one. A final read at a
fixed address provides a complete signed record to the lottery even on
a zero-depth path and after arbitrary previous signal outcomes.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels Transfer FiniteMenu FiniteMenu.Simulation MeasuredSample
open scoped Classical
noncomputable section

variable {Q Y Z : Type} {F G : Finset (Form Q)} {h : List Q} {d q b : ℕ}

/-- A deterministic output map preserves the paid and signal budgets. -/
def report (u : Y → Z) :
    {h : List Q} → {d b : ℕ} → Tree (menu F) Y h d b → Tree (menu F) Z h d b
  | _, _, _, .output y => .output (u y)
  | _, _, _, .query a k => .query a fun r => report u (k r)
  | _, _, _, .signal a k => .signal a fun r => report u (k r)

theorem payoff_report [Fintype Q] (u : Y → Z) (t : Tree (menu F) Y h d b)
    (x : Q → ℝ) (g : Z → ℝ) :
    payoff (menu F) x g (report u t) = payoff (menu F) x (g ∘ u) t := by
  induction t with
  | output => rfl
  | query _ _ ih => exact ih _
  | signal _ _ ih => simp only [report, payoff, Kernels.mix, ih]

def after (hf : G ⊆ F) (a : Q)
    (k : (l : List Q) → Menu.Signs ↥F → Y → Tree (menu F) Z l d b) :
    {h : List Q} → {q : ℕ} → Plan Q (Menu.Signs ↥G) Y q →
      Tree (menu F) Z h (d + 1 + q) b
  | h, q, .output y => widen (.query a fun v => k (a :: h) v y) (Nat.le_add_right _ q) le_rfl
  | _, _, .query i t => .query i fun v => after hf a k (t ((inclusion hf).decode v))

theorem payoff_after [Fintype Q] (hf : G ⊆ F) (a : Q)
    (k : (l : List Q) → Menu.Signs ↥F → Y → Tree (menu F) Z l d b)
    (t : Plan Q (Menu.Signs ↥G) Y q) (x : Q → ℝ) (g : Z → ℝ) :
    payoff (menu F) x g (after (h := h) hf a k t) =
      let z := SignOracle.finish (observe G) x h t
      payoff (menu F) x g (k (a :: z.1) (observe F x (a :: z.1)) z.2) := by
  induction t generalizing h with
  | output =>
    rw [after, payoff_widen]
    rfl
  | query i next ih =>
    rw [after, payoff, Simulation.decode_eq]
    exact ih _

/-- This finite expansion is chosen without knowing a table or a prior.
It covers every possible sign reply and every coordinate itinerary of
the local pricing plan. -/
def absoluteMenu (G : Finset (Form Q)) (K : Type) [Fintype K] : Finset (Form Q) :=
  G ∪ univ.biUnion (fun y : K → ↥G => univ.biUnion fun v : Menu.Signs ↥G =>
    masses (fun i => absolute (y i).property v))

theorem absolute_in [Fintype Y] (y : Y → ↥G) (v : Menu.Signs ↥G)
    (hl : absoluteMenu G Y ⊆ F) :
    masses (fun i => absolute (y i).property v) ⊆ F := by
  intro a ha
  exact hl (mem_union_right _ (mem_biUnion.mpr ⟨y, mem_univ _, mem_biUnion.mpr
    ⟨v, mem_univ _, ha⟩⟩))

end
end SFM.InternalPrice
