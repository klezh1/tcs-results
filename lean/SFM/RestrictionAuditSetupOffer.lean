module

public import SFM.RestrictionAuditSetupChain

/-!
# Offer families for the calibration and the bank

The predicate of paid stamps is allowed to shrink to any subset of
the pre-declared finite alphabet. Thus the maps used to reconstruct
a concrete phase need not themselves be present in the policy menu.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup
open Finset MeasuredSample PriceTransport SlabSlack
open scoped Classical
noncomputable section

variable {α : Type} [DecidableEq α]

def issue (S : Finset (Stamp α)) (v : Goal α (Stamp α)) : Offer α (Stamp α) :=
  ⟨accept S,Stamp.cost,v⟩

def offers (C : Finset (Stamp α)) (V : Finset (Goal α (Stamp α))) :=
  univ.image fun z : ↥C.powerset × ↥V => issue z.1.val z.2.val

theorem issue_mem {S C : Finset (Stamp α)} {V : Finset (Goal α (Stamp α))}
    {v : Goal α (Stamp α)} (hs : S ⊆ C) (hv : v ∈ V) :
    issue S v ∈ offers C V :=
  mem_image.mpr ⟨(⟨S,mem_powerset.mpr hs⟩,⟨v,hv⟩),mem_univ _,rfl⟩

variable [Fintype α]

def plain (C : Finset (Stamp α)) (q b : ℕ) (δ : ℝ) :=
  univ.image fun z : Finset (Finset α) × ↥C.powerset =>
    issue z.2.val (sampler z.1 q b δ z.2.val)

theorem plain_mem {C S : Finset (Stamp α)} (hs : S ⊆ C)
    (U : Finset (Finset α)) (q b : ℕ) (δ : ℝ) :
    issue S (sampler U q b δ S) ∈ plain C q b δ :=
  mem_image.mpr ⟨(U,⟨S,mem_powerset.mpr hs⟩),mem_univ _,rfl⟩

variable {J : Type} {Y : J → Type} {μ : SlabSlack.Law J} {E : ∀ j, History α → Y j → Prop}
    {P : ∀ j, Table α → Y j → Prop} {c : ∀ j, Y j → Table α → ℝ} {C : Finset (Stamp α)}
    {q b M r : ℕ} {δ : ℝ} {h : History α}

theorem selected_mem (hm : μ.support.card ≤ M) :
    issue (available μ (menus E P c C)) (select μ E P c C h q b r δ) ∈
      offers C (experiments C M q b r δ) :=
  issue_mem (fun _ hw => (mem_filter.mp (available_sub μ E P c C hw)).1) (select_mem hm)

theorem Task.offer_timed (A : Task μ E P c C h q b δ) (r : ℕ) :
    let B := issue (available μ (menus E P c C)) (select μ E P c C h q b r δ)
    Timed h ((r+1)*q) ((r+1)*(b+μ.support.card)) B.decoder B.joint := by
  dsimp only
  apply Offer.timed _ (A.timed r)
  intro l s hs
  obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hs.1
  obtain ⟨y,hy,he,_⟩ := witness E P c C (j := j) (l := l) (s := s) ⟨hz,hs.2⟩
  change Measured l s.cost
  rw [← he]
  exact A.measured j hj l y hy

end
end SFM.RestrictionAudit.Setup
