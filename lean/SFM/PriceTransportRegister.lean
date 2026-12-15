module

public import SFM.PriceTransportJoin
public import SFM.PriceTransportAdjustmentStock
public import SFM.PriceTransportCertificate
public import SFM.RestrictionAuditSignedFamily
public import SFM.MeasuredSampleVisitSite
public import SFM.FiniteMenuStockSize

/-!
# One prior-independent register for all exterior samples

A fixed mesh depth is enough for every comparison in a launch.
The old labels in a paid calibration need not be the labels of the
current setting. Every map between the two finite label sets is
included before any unknown table is chosen.
-/

@[expose] public section
namespace SFM.PriceTransport.Register
open Finset MeasuredSample RestrictionAudit InformationCost Repair.Phases.Scores
open CenterUpdate.Host.Epoch.Projection
open scoped Classical
noncomputable section

variable {n m d t u : ℕ}

abbrev Draw (n : ℕ) (ι : Type) := PairDraw (Table (Fin n)) (Option ι)

def original (n m d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] : Finset (Draw n ι) :=
  MarkStock.stock (MarkStock.level {publicPriority m} (2^d)
    (Fintype.card (Signs (Field m d)) * (2*2^d))
    (Threshold.levels n) 16 (Threshold.rounds n) (Threshold.rounds n)
    (Fin n) ι Model.targetOrder) d ((overhead n)^256)

def renamed (n m d : ℕ) (ι : Type) [Fintype ι] (κ : Type) [Fintype κ] [DecidableEq κ] :
    Finset (Draw n ι) :=
  (original n m d κ).biUnion fun a =>
    univ.image fun e : Option κ → Option ι => a.relabel e

def birth (n m : ℕ) (ι : Type) [Fintype ι] : Finset (Draw n ι) :=
  (range (Threshold.depth n + 1)).biUnion fun d =>
    (range (n+1)).biUnion fun u =>
      univ.biUnion fun V : Finset (Finset (Fin u)) => renamed n m d ι ↥V

def shifts (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] : Finset (Draw n ι) :=
  (range (n+1)).biUnion fun k =>
    Adjustment.stock (Fin k) (Fin n) ι (n^48) (FiniteMenu.Global.stockAt n).numbers

def pool (n : ℕ) : Signed.Stock.Family n := fun m _ U =>
  birth n m ↥U ∪ ((birth n m ↥U) ×ˢ (shifts n ↥U)).image
    (fun ab => ab.1.subtract ab.2)

def height (n : ℕ) := Signed.Stock.ceiling (pool n) n (n^49)

theorem birth_mem {ι : Type} [Fintype ι] {V : Finset (Finset (Fin u))}
    {a : Draw n ↥V} (hd : d ≤ Threshold.depth n) (hu : u ≤ n)
    (ha : a ∈ original n m d ↥V) (e : Option ↥V → Option ι) :
    a.relabel e ∈ birth n m ι :=
  mem_biUnion.mpr ⟨d,mem_range.mpr (Nat.lt_succ_of_le hd),
    mem_biUnion.mpr ⟨u,mem_range.mpr (Nat.lt_succ_of_le hu),
      mem_biUnion.mpr ⟨V,mem_univ _,mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨e,mem_univ _,rfl⟩⟩⟩⟩⟩

variable {U : Finset (Finset (Fin t))} {a b : Draw n ↥U}

theorem reference (ha : a ∈ birth n m ↥U) : a ∈ pool n m t U :=
  mem_union_left _ ha

theorem adjusted (ha : a ∈ birth n m ↥U) (hb : b ∈ shifts n ↥U) :
    a.subtract b ∈ pool n m t U :=
  mem_union_right _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩)

end
end SFM.PriceTransport.Register
