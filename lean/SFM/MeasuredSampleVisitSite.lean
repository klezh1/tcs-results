module

public import SFM.MeasuredSampleVisitSupport
public import SFM.LiveProgressTerminal

/-!
# The transport visit attached to a live quotient

The physical table is on Fin n. The birth labels and the current
atom labels can differ. The active coordinate list, dyadic depth,
distance and geometric constants are fixed by the live projection.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection

open Finset Budget RestrictionAudit Repair Repair.Dyadic Repair.Phases
open PriceTransport LiveProgress LiveProgress.Reset MeasuredSample InformationCost
open PriceTransport.Model.Visit
open scoped Classical
noncomputable section

variable {L Ω κ : Type} [Fintype L] [Fintype Ω] [Fintype κ] [DecidableEq κ]
    {s : Budget.Scale} {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω}
    {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m} (J : Projection W g)
    {k : E.SlotIndex} (D : Design W.current k n (mesh s)) (ρ : Labels (Fin n) (Fin m))
    (B : PriceTransport.Model (Fin m) (Fin n) ℕ κ (Field m (mesh s)))
    (U : Finset (Fin m)) (j : ℕ)


def priceVisit : PriceTransport.Model.Visit B (J.model D ρ) :=
  standard B (J.model D ρ) U j (mesh s) _ _ _ (J.model_geometry D ρ)

local notation "V" => J.priceVisit D ρ B U j

theorem price_rate (h : Large s n) (hm : m ≤ n) :
    MeasuredSample.Mesh.Bin.Rate κ (V).m (V).L (V).J (V).C :=
  standard_rate B (J.model D ρ) U j (mesh s) _ _ _ (J.model_geometry D ρ) h hm

theorem price_valid (h : Large s n) (hm : m ≤ n) (hc : B.Changes (J.model D ρ) U j)
    (hsmall : (V).Small (n^40)) : (V).Valid :=
  standard_valid B (J.model D ρ) U j (mesh s) _ _ _ (J.model_geometry D ρ)
    h hm hc rfl rfl hsmall.groups

theorem price_error (h : Large s n) (hsmall : (V).Small (n^40))
    (a : Option (B.Bank (mesh s))) :
    (V).error + (V).exposure a ≤ 1/(4*(n:ℝ)^200) :=
  standard_error B (J.model D ρ) U j (mesh s) _ _ _ (J.model_geometry D ρ)
    h hsmall a

/-- The birth priority is fixed before seeing the retained law. -/
def publicPriority (m : ℕ) : Fin m ↪ ℕ where
  toFun i := (Fintype.equivFin (Index m) (.inr i)).val + 1
  inj' _ _ h := Sum.inr.inj ((Fintype.equivFin (Index m)).injective
    (Fin.ext (Nat.add_right_cancel h)))

theorem priority_eq : (J.model D ρ).priority = publicPriority m := by
  apply Function.Embedding.ext
  intro i
  change Host.priority E.B.lo E.B.hi (.inr i) = _
  simp [Host.priority,J.naming.low,J.naming.high]
  rfl

end
end SFM.CenterUpdate.Host.Epoch.Projection
