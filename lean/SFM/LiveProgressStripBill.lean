module

public import SFM.LiveProgressStripMeasure

/-!
# Transfer of the sparse activation test

A common strip list, its four restricted prices, and the clock determine
both the acceptance test and the dyadic activation probability.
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

namespace SameStrip

private theorem weighted {a b : List (ℝ × ℝ)} (h : a = b)
    (u : Fin a.length → ℝ) (v : Fin b.length → ℝ)
    (hf : ∀ x y, a.get x = b.get y → u x = v y) :
    ∑ x, ((a.get x).2 - (a.get x).1)*u x =
      ∑ y, ((b.get y).2 - (b.get y).1)*v y := by
  subst b
  exact sum_congr rfl fun x _ => congrArg (_ * ·) (hf x x rfl)

variable {A : D.Plans J.active} {B : D'.Plans J'.active}
    (hs : (A j).strips i w = (B j).strips i' w)
    {x : (A j).Ticket i w} {y : (B j).Ticket i' w}
    (ht : ((A j).strips i w).get x = ((B j).strips i' w).get y)

include p hs

theorem bill_eq :
    (A j).survey.bill F₀ i w = (B j).survey.bill F₁ i' w := by
  rw [(A j).integral, (B j).integral]
  exact weighted hs _ _ (p.mass_eq ρ f (A := A) (B := B))

include ht

theorem acceptable_eq :
    (A j).acceptable i w F₀ x ↔ (B j).acceptable i' w F₁ y := by
  change (A j).survey.bill F₀ i w ≤ 2 * H₀ * (A j).mass i w F₀ x ↔
    (B j).survey.bill F₁ i' w ≤ 2 * H₁ * (B j).mass i' w F₁ y
  rw [p.bill_eq ρ f (A := A) (B := B) hs,p.height,p.mass_eq ρ f (A := A) (B := B) x y ht]

theorem probability_eq :
    (A j).probability i w F₀ x = (B j).probability i' w F₁ y := by
  unfold Plan.probability
  rw [p.bill_eq ρ f (A := A) (B := B) hs, p.mass_eq ρ f (A := A) (B := B) x y ht]
  exact congrArg₂ (fun c h => BaseField.activation (Plan.cutoff c) _
    (2 * h * (B j).mass i' w F₁ y)) p.tick_count p.height

end SameStrip
end
end SFM.LiveProgress.Reset.Projection
