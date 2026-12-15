module

public import SFM.BaseFieldPrimaryTransfer
public import SFM.BaseFieldChartPrice

/-!
# Replaying primary trial measurements

Equal ordinal charts and corresponding phases give the very same
linear forms for both calibration readings. In particular, the
unchanged addresses suffice after a change of ambient labels.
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
    (hA : 0 < A) (t : ℝ × Fin (phases d))
    (hs : Fintype.card (Fin g.size) ≤ n) (hs' : Fintype.card (Fin g'.size) ≤ n)

include p

variable (ρ : Labels (Fin n) (Fin m))
  {τ : Instruction (Fin g.size) J.active.Index → ℝ}
  {τ' : Instruction (Fin g'.size) J'.active.Index → ℝ}
  (ht : HEq (stored τ ∘ (wire J (FilterMesh.width (Sigma.fst w)) (Sigma.snd w) x).push)
    (stored τ' ∘ (wire J' (FilterMesh.width (Sigma.fst w)) (Sigma.snd w) x').push))

local notation "S₁" => D.primaryDesign J.active (Sigma.fst w) x hA t hs
local notation "S₂" => D'.primaryDesign J'.active (Sigma.fst w) x' hA t hs'
local notation "P₁" => prior J.active.layout (FilterMesh.width (Sigma.fst w)) (Sigma.snd w)
local notation "P₂" => prior J'.active.layout (FilterMesh.width (Sigma.fst w)) (Sigma.snd w)
local notation "π₁" => RestrictionAudit.expand (compose ρ g.labels)
local notation "π₂" => RestrictionAudit.expand (compose ρ g'.labels)

include ht

set_option maxHeartbeats 1800000 in
theorem price_eq (f : Addr n → ℝ) (off : ℝ) :
    (S₁).M (fun U => f (π₁ U) - off) P₁ τ = (S₂).M (fun U => f (π₂ U) - off) P₂ τ' ∧
    (S₁).L (fun U => f (π₁ U) - off) τ = (S₂).L (fun U => f (π₂ U) - off) τ' := by
  let L := Design.localPort J.active (Sigma.fst w) x
  let L' := Design.localPort J'.active (Sigma.fst w) x'
  have he := p.chart_eq x x' hA t hs hs'
  have hv := (D.primaryChart J.active (Sigma.fst w) x hA t hs).price_heq _ he
    ((fun U => f (π₁ U) - off) ∘ L.side)
    ((fun U => f (π₂ U) - off) ∘ L'.side)
    (stored τ ∘ L.push) (stored τ' ∘ L'.push)
    (fun U => congrArg (fun a => f a - off)
      (p.clean.address (FilterMesh.width (Sigma.fst w)) (Sigma.snd w) ρ x x' U)) ht
  have a₁ := (D.primaryMirror J.active w.1 x hA t).install_M (Design.local_order J.active w.1 x)
    rfl (D.primary_stock J.active w.1 x hA t hs) (D.primary_ordered J.active w.1 x hA t)
    (fun U => f (π₁ U) - off) τ
  have a₂ := (D'.primaryMirror J'.active w.1 x' hA t).install_M (Design.local_order J'.active w.1 x')
    rfl (D'.primary_stock J'.active w.1 x' hA t hs') (D'.primary_ordered J'.active w.1 x' hA t)
    (fun U => f (π₂ U) - off) τ'
  have b₁ := (D.primaryMirror J.active w.1 x hA t).install_L (Design.local_order J.active w.1 x)
    rfl (D.primary_stock J.active w.1 x hA t hs) (D.primary_ordered J.active w.1 x hA t)
    (fun U => f (π₁ U) - off) τ
  have b₂ := (D'.primaryMirror J'.active w.1 x' hA t).install_L (Design.local_order J'.active w.1 x')
    rfl (D'.primary_stock J'.active w.1 x' hA t hs') (D'.primary_ordered J'.active w.1 x' hA t)
    (fun U => f (π₂ U) - off) τ'
  exact ⟨a₁.trans (hv.1.trans a₂.symm),b₁.trans (hv.2.trans b₂.symm)⟩

variable {M : FiniteMenu.Global n} {paid paid' : List (Addr n)}

def transfer_measured (T₀ : (S₁).Measured P₁ π₁ M paid τ) (hh : paid ⊆ paid') : (S₂).Measured P₂ π₂ M paid' τ' := by
  refine ⟨T₀.M,T₀.L,T₀.memM,T₀.memL,?_,?_,?_,?_⟩
  · exact fun q hq => T₀.paidM q (fun z => hq (hh z))
  · exact fun q hq => T₀.paidL q (fun z => hq (hh z))
  · exact fun f off => (T₀.exactM f off).trans (p.price_eq x x' hA t hs hs' ρ ht f off).1
  · exact fun f off => (T₀.exactL f off).trans (p.price_eq x x' hA t hs hs' ρ ht f off).2

theorem table_price (T₀ : (S₁).Measured P₁ π₁ M paid τ) (f : Addr n → ℝ) :
    (S₁).M (table (compose ρ g.labels) f) P₁ τ = (S₂).M (table (compose ρ g'.labels) f) P₂ τ' ∧
    (S₁).L (table (compose ρ g.labels) f) τ = (S₂).L (table (compose ρ g'.labels) f) τ' := by
  have hz := p.price_eq x x' hA t hs hs' ρ ht f (f (π₂ ∅))
  exact ⟨(T₀.exactM f (f (π₁ ∅))).symm.trans ((T₀.exactM f (f (π₂ ∅))).trans hz.1),
    (T₀.exactL f (f (π₁ ∅))).symm.trans ((T₀.exactL f (f (π₂ ∅))).trans hz.2)⟩

end
end SFM.LiveProgress.Reset.Projection.SamePrimary
