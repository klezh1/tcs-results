module

public import SFM.BaseFieldSparseBudget
public import SFM.CenterUpdateSliceTickets

/-!
# Sparse readings on an unchanged physical strip

Both the bias budget and every ticket mass are determined by the
same local minor. The exterior set cancels before the comparison,
so no assumption on unrelated labels is needed.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Sparse.Parity
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    {J : Projection W g} {J' : Projection Y g'}
    {d : ℕ} {k k' : E.SlotIndex}
    {D : Design W.current k n d} {D' : Design Y.current k' n d}
    {j : Design.Entries (Index m) E.SlotIndex n}
    {i : D.Groups j} {i' : D'.Groups j} {w : Rows (n^2)}
    (p : SameStrip J J' D D' j i i' w)
    (ρ : Labels (Fin n) (Fin m)) (f : Finset (Fin n) → ℝ)

local notation "H₀" => Design.height D j i
local notation "H₁" => Design.height D' j i'
local notation "q₀" => J.active.layout.q
local notation "q₁" => J'.active.layout.q
local notation "F₀" => Competitor.table J.active.layout.A (table (compose ρ g.labels) f)
local notation "F₁" => Competitor.table J'.active.layout.A (table (compose ρ g'.labels) f)

namespace Clean

theorem shifted_minor {a b : ℝ} {z z' : Fin 2}
    (C : Clean J J' (BaseField.Windows.lo a (number z w) - a/4)
      (BaseField.Windows.hi a (number z w) + a/4))
    (ha : a = b) (hz : z = z')
    (U : Finset (Region a z w q₀)) :
    restricted a z w q₀ F₀ U =
      restricted b z' w q₁ F₁
        (U.map (C.reindex ha (congrArg (fun u => number u w) hz)).toEmbedding) := by
  subst b z'
  exact C.minor_eq a (number z w) ρ f U

end Clean

namespace SameStrip

private theorem gap {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (u : Finset α → ℝ) (v : Finset β → ℝ)
    {a b : Finset α} {a' b' : Finset β}
    (hu : ∀ U, u U = v (U.map e.toEmbedding))
    (hm : ∀ l, (l ∈ a ↔ e l ∈ a') ∧ (l ∈ b ↔ e l ∈ b')) :
    Folds.gap u a b = Folds.gap v a' b' := by
  have h : ∀ (c : Finset α) (c' : Finset β), (∀ x, x ∈ c ↔ e x ∈ c') →
      c.map e.toEmbedding = c' := by
    intro c c' hc
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    change e.toEmbedding x ∈ _ ↔ _
    rw [mem_map']
    exact hc x
  simp only [Folds.gap,hu,map_inter,map_union,h a a' (fun l => (hm l).1),
    h b b' (fun l => (hm l).2)]

include p

theorem budget_eq :
    budget H₀ i.2 w q₀ F₀ (D.fresh J.active j) (D.both J.active) =
    budget H₁ i'.2 w q₁ F₁ (D'.fresh J'.active j) (D'.both J'.active) := by
  rw [← p.height,← p.parity]
  exact p.band.clean.row_budget H₀ i.2 w ρ f D D' j p.band.fixed p.band.sheet

variable {A : D.Plans J.active} {B : D'.Plans J'.active}

set_option maxHeartbeats 1000000 in
theorem mass_eq (x : (A j).Ticket i w) (y : (B j).Ticket i' w)
    (ht : ((A j).strips i w).get x = ((B j).strips i' w).get y) :
    (A j).mass i w F₀ x = (B j).mass i' w F₁ y := by
  rw [← (A j).gap_local,← (B j).gap_local]
  exact gap p.labels _ _ (p.band.clean.shifted_minor ρ f p.height p.parity)
    (p.masks (A := A) (B := B) x y ht)

end SameStrip
end
end SFM.LiveProgress.Reset.Projection
