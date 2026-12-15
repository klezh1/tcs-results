module

public import SFM.BaseFieldPrimaryMeasured
public import SFM.BaseFieldPrimaryMass
public import SFM.FiniteMenuLedger

/-!
# A winning primary trial on the new measured layout

The old sign comparisons select a threshold and phase on the
remaining rows. Local address agreement transfers the offer and both
prices to the canonical design recovered at the current visit.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection.SamePrimary
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Repair Repair.Port BaseField BaseField.Windows FiniteMenu.Catalogue InternalPrice.Install
open FilterMesh FilterPilot
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m d A : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row}
    {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'}
    {g g' : Ground m} {J : Projection W g} {J' : Projection Y g'}
    {k k' : E.SlotIndex} {D : Design W.current k n d} {D' : Design Y.current k' n d}
    {w : Window (Index m) d} (p : SamePrimary J J' D D' w)

variable (x : Region (FilterMesh.width (Sigma.fst w)) (Sigma.snd w) J.active.layout.q) (x' : Region (FilterMesh.width (Sigma.fst w)) (Sigma.snd w) J'.active.layout.q)
    (hA : 0 < A)
    (hs : Fintype.card (Fin g.size) ≤ n) (hs' : Fintype.card (Fin g'.size) ≤ n)

include p

variable (ρ : Labels (Fin n) (Fin m))
  {τ : Instruction (Fin g.size) J.active.Index → ℝ}
  {τ' : Instruction (Fin g'.size) J'.active.Index → ℝ}
  (ht : HEq (stored τ ∘ (wire J (FilterMesh.width (Sigma.fst w)) (Sigma.snd w) x).push)
    (stored τ' ∘ (wire J' (FilterMesh.width (Sigma.fst w)) (Sigma.snd w) x').push))


local notation "h₀" => FilterMesh.width (Sigma.fst w)
local notation "φ₁" => Windows.pull D.bank (plateau d) (lift J.active) (Sigma.fst w)
local notation "P₁" => prior J.active.layout h₀ (Sigma.snd w)
local notation "S₁" => D.primaryDesign J.active (Sigma.fst w) x hA
local notation "S₂" => D'.primaryDesign J'.active (Sigma.fst w) x' hA

variable {M : FiniteMenu.Global n} {f : Ω → Addr n → ℝ}
    {paid : List (Addr n)} {rows rows' : Finset Ω}
    (X : Design.Inspection (k := k') J'.active M f (compose ρ g'.labels) paid rows')
    {l : List (Instruction (Fin g'.size) J'.active.Index)}

set_option maxHeartbeats 1000000 in
def measured_offer (H : FilterMesh.Offer J.active.layout.q φ₁ w.1 w.2 rows
      (fun o => Competitor.table J.active.layout.A (table (compose ρ g.labels) (f o))))
    (sub : X.μ.support ⊆ rows) : D'.offerAt J'.active X.U.frame w := by
  let T := p.transfer_offer ρ f H sub
  have he (o : Ω) (ho : o ∈ X.μ.support) :
      Sparse.oracle X.U.frame o =
        Competitor.table J'.active.layout.A (table (compose ρ g'.labels) (f o)) := by
    rw [Sparse.oracle,X.table_eq o ho]
  exact {
    y := H.y
    on_grid := H.on_grid
    lower := H.lower
    upper := H.upper
    depth := H.depth
    cap := H.cap
    positive o ho := by rw [he o ho]; exact T.positive o ho
    accept o ho := by rw [he o ho]; exact T.accept o ho
    exact o ho := by rw [he o ho]; exact T.exact o ho
    cell := H.cell
  }

include ht

set_option maxHeartbeats 1600000 in
theorem transfer_selected (H : FilterMesh.Offer J.active.layout.q φ₁ w.1 w.2 rows
      (fun o => Competitor.table J.active.layout.A (table (compose ρ g.labels) (f o))))
    (sub : X.μ.support ⊆ rows) (phase : Fin (phases d))
    (hm : (S₁ (H.y,phase) hs).Measured P₁ (RestrictionAudit.expand (compose ρ g.labels)) M X.m τ)
    (hacts : (S₂ (H.y,phase) hs').acts ⊆ l)
    (hprice : ∀ o ∈ X.μ.support, (1:ℝ)/2^H.depth *
      ((S₁ (H.y,phase) hs).M (table (compose ρ g.labels) (f o)) P₁ τ +
        (S₁ (H.y,phase) hs).L (table (compose ρ g.labels) (f o)) τ / (A:ℝ)^2) ≤
      8 * InformationCost.sparseRate n * D.primaryBudget J.active w.1 w.2 (table (compose ρ g.labels) (f o))) :
    Nonempty (D'.Selected J'.active X.U.frame w hA l τ') := by
  refine ⟨⟨p.measured_offer ρ X H sub,x',phase,S₂ (H.y,phase) hs',
    D'.chart_built J'.active w.1 x' hA (H.y,phase) hs',hacts,?_⟩⟩
  intro o ho
  obtain ⟨ha,hb⟩ := p.table_price x x' hA (H.y,phase) hs hs' ρ ht hm (f o)
  have hh := hprice o ho
  rw [ha,hb,p.primaryBudget_eq ρ (f o)] at hh
  rw [X.table_eq o ho]
  exact hh

end
end SFM.LiveProgress.Reset.Projection.SamePrimary
