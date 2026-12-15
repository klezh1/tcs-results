module

public import SFM.MeasuredSampleVisitSite

/-!
# One prior-independent menu size for the transport batch

At dimension n the unknown birth size lies between zero and n and
the unknown mesh depth never exceeds the public dyadic bound. The
catalogue also ranges over all atom families and paid histories.
It contains the actual visits for all posterior laws.
-/

@[expose] public section
namespace SFM.PriceTransport.Model.Visit

open Finset MeasuredSample RestrictionAudit Repair Repair.Phases.Scores InformationCost
open CenterUpdate.Host.Epoch.Projection
open scoped Classical
noncomputable section

def reportStock (n m d : ℕ) :=
  Setup.universal {publicPriority m} (2^d) (Fintype.card (Signs (Field m d)) * (2*2^d))
    (Threshold.levels n) 16 (Threshold.rounds n) (Threshold.rounds n) d ((overhead n)^256)
    (Fin n) n (Setup.bank (Threshold.levels n) 16 (Threshold.rounds n) n (Fin n))

def agenda (n m d : ℕ) :=
  catalogue (bankStock (Fin n) (Threshold.levels n) 16 (Threshold.rounds n) n)
    (reportStock n m d) (n^40) (Threshold.rounds n) (((2*n : ℕ) : ℝ)^(-(300:ℝ)))

def globalStock (n : ℕ) :=
  (range (n+1)).biUnion fun m => (range (Threshold.depth n + 1)).biUnion (agenda n m)

def height (n : ℕ) := Setup.Offer.height (globalStock n) (n^50) (n^50) n

end
end SFM.PriceTransport.Model.Visit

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


local notation "V" => J.priceVisit D ρ B U j

theorem price_stock (hm : m ≤ n) : (V).secondStock ⊆ reportStock n m (mesh s) := by
  change Setup.guarded {(J.model D ρ).priority} (2^mesh s)
    (Fintype.card (Scores.Signs (Field m (mesh s))) * (2*2^mesh s))
    (Threshold.levels n) 16 (Threshold.rounds n) (Threshold.rounds n) (mesh s)
    ((overhead n)^256) (Fin n) J.active.Index
    (Setup.bank (Threshold.levels n) 16 (Threshold.rounds n) n (Fin n)) ⊆ _
  rw [J.priority_eq D ρ]
  exact Setup.guarded_sub _ _ _ _ _ _ _ _ _ _ _ _ (g.size_le.trans hm)
    (univ.image J.active.part)

theorem price_mem (h : Large s n) (hm : m ≤ n) (hc : B.Changes (J.model D ρ) U j)
    (hsmall : (V).Small (n^40))
    {h₀ : History (Fin n)} {a : Option (B.Bank (mesh s))}
    (hs : (V).paidBefore h₀ a) (W' : Finset (Finset (Fin n))) :
    (V).batch h₀ W' a ∈ globalStock n := by
  have hd := Threshold.mesh_code h (Repair.Dyadic.choose s).choose_spec
  exact mem_biUnion.mpr ⟨m,mem_range.mpr (Nat.lt_succ_of_le hm),
    mem_biUnion.mpr ⟨mesh s,mem_range.mpr (Nat.lt_succ_of_le hd),
      batch_mem (J.price_valid D ρ B U j h hm hc hsmall) hsmall
        (J.price_stock D ρ B U j hm) hs W'⟩⟩

end
end SFM.CenterUpdate.Host.Epoch.Projection
