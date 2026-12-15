module

public import SFM.BaseFieldPrimaryTransfer
public import SFM.RepairPortPrimary

/-!
# The active profile along a clean visit

The pilot computes the profile on the full layout, while the
persistent chart retains just the enlarged interval. Restricting
before comparison preserves both the activation and the fee.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection.SamePrimary
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Repair Repair.Port BaseField BaseField.Windows FiniteMenu.Catalogue InternalPrice.Install
open FilterMesh FilterPilot
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m d : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} {J : Projection W g} {J' : Projection Y g'}
    {k k' : E.SlotIndex} {D : Design W.current k n d} {D' : Design Y.current k' n d}
    {w : Window (Index m) d} (p : SamePrimary J J' D D' w)

variable (ρ : Labels (Fin n) (Fin m)) (f : Addr n → ℝ)

local notation "h₀" => FilterMesh.width (Sigma.fst w)
local notation "φ₁" => Windows.pull D.bank (plateau d) (lift J.active) (Sigma.fst w)
local notation "φ₂" => Windows.pull D'.bank (plateau d) (lift J'.active) (Sigma.fst w)
local notation "f₁" => Competitor.table J.active.layout.A (table (compose ρ g.labels) f)
local notation "f₂" => Competitor.table J'.active.layout.A (table (compose ρ g'.labels) f)

include p

theorem profile_at {y : ℝ} (hl : lo h₀ w.2 < y) (hu : y ≤ hi h₀ w.2) :
    Folds.profile f₁ J.active.layout.q φ₁ y = Folds.profile f₂ J'.active.layout.q φ₂ y := by
  have h₁ := pull_bound D.bank (lift J.active) (plateau_pos d).le (plateau_lt d)
    (Repair.Dyadic.unit_pos d) w.1
  have h₂ := pull_bound D'.bank (lift J'.active) (plateau_pos d).le (plateau_lt d)
    (Repair.Dyadic.unit_pos d) w.1
  refine (restricted_profile h₁ hl hu _ _).symm.trans (Eq.trans ?_ (restricted_profile h₂ hl hu _ _))
  apply Port.profile_eq (p.clean.regionEquiv h₀ w.2)
  · exact p.clean.minor_eq h₀ w.2 ρ f
  · exact p.clean.q_eq
  · exact fun i => p.clean.pull_eq D D' p.fixed i w.1

theorem fee_eq :
    FilterMesh.fee J.active.layout.q φ₁ w.1 w.2 f₁ =
    FilterMesh.fee J'.active.layout.q φ₂ w.1 w.2 f₂ := by
  unfold FilterMesh.fee Folds.sweep
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hy
  exact congrArg (Widths.levelGap (FilterMesh.points d) y * ·) (p.profile_at ρ f hl hu)

theorem cost_eq {y : ℝ} (hl : lo h₀ w.2 < y) (hu : y ≤ hi h₀ w.2) :
    FilterMesh.cost J.active.layout.q φ₁ w.1 y f₁ =
    FilterMesh.cost J'.active.layout.q φ₂ w.1 y f₂ :=
  congrArg (2 * h₀ * ·) (p.profile_at ρ f hl hu)

variable {rows rows' : Finset Ω} (x : Ω → Addr n → ℝ)
set_option maxHeartbeats 1000000 in
def transfer_offer
    (Z₀ : FilterMesh.Offer J.active.layout.q φ₁ w.1 w.2 rows
      (fun o => Competitor.table J.active.layout.A (table (compose ρ g.labels) (x o))))
    (hr : rows' ⊆ rows) :
    FilterMesh.Offer J'.active.layout.q φ₂ w.1 w.2 rows'
      (fun o => Competitor.table J'.active.layout.A (table (compose ρ g'.labels) (x o))) where
  y := Z₀.y
  on_grid := Z₀.on_grid
  lower := Z₀.lower
  upper := Z₀.upper
  depth := Z₀.depth
  cap := Z₀.cap
  positive o ho := by
    rw [← p.fee_eq ρ (x o)]
    exact Z₀.positive o (hr ho)
  accept o ho := by
    rw [← p.fee_eq ρ (x o),← p.cost_eq ρ (x o) Z₀.lower Z₀.upper]
    exact Z₀.accept o (hr ho)
  exact o ho := by
    rw [← p.fee_eq ρ (x o),← p.cost_eq ρ (x o) Z₀.lower Z₀.upper]
    exact Z₀.exact o (hr ho)
  cell := Z₀.cell

end
end SFM.LiveProgress.Reset.Projection.SamePrimary
