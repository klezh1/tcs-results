module

public import SFM.PriceTransportAdjustmentIdentity

/-!
# Transport control on the same comparison ledger

Only labels in the two current orders need to fit the signed price
metric. A query is therefore legal even when an excluded label lies at
positive distance from its tile representative.
-/

@[expose] public section
namespace SFM.PriceTransport.Adjustment
open Finset Slab SlabSlack MeasuredSample InternalPrice.PilotRoute BaseField
open scoped Classical
noncomputable section

variable {α β ι W : Type} [Fintype W] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {S : Setup α ι W} {A : ι → Finset α} {φ : Finset α → Finset β}

variable (D : Option ι → Option ι → ℝ)

def fitsBook (B : Book α ι) :=
  ∀ I ∈ B.acts, (I.pilot (B.time I)).FitsOn I.old (fun i j => D (some i) (some j))

omit [Fintype W] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem fitsEntry (hd : ∀ w, fitsBook D (S.window w)) (j : S.Address) :
    Fits D (entry S j) := by
  let B := S.window j.1
  let I := B.instr j.2.1
  let p := B.pilot j.2.1
  let b := j.2.2.2
  let n := j.2.2.1
  have hm : (Pilot.order I.old I.newOrder b).Perm I.old := by
    rw [Pilot.order]
    split
    · exact .refl _
    · exact I.perm.symm
  intro w hw i hi k hk
  have hw' : w ∈ Path.state p.mask (Pilot.order I.old I.newOrder b) n := hw
  exact hd j.1 I (B.acts.get_mem _) n n.isLt _
    (hm.mem_iff.mp (Path.mem p.mask _ hw' hk)) _
    (hm.mem_iff.mp (Path.mem p.mask _ hw' hi)) (Path.agree p.mask _ hw' hk hi)

theorem controlled {f : Table β} (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hf : IsSubmodular (table φ f)) (hd : ∀ w, fitsBook D (S.window w))
    (i : Fin (correction S A φ).n) :
    let d := correction S A φ
    |d.coeff f i| * D (d.left f i) (d.right f i) ≤ S.total A (table φ f) :=
  (bound ha hf (ledger_ok S) (fun _ => fitsEntry D hd _) i).trans_eq (tariff_eq S A φ f)

end
end SFM.PriceTransport.Adjustment

namespace SFM.BaseField.Execution
open Finset Slab SlabSlack LiveProgress PriceTransport Adjustment
open scoped Classical
noncomputable section

variable {α ι W σ β Ω : Type} [Fintype α] [Fintype ι] [Fintype σ] [Fintype W]
  [DecidableEq α] [DecidableEq ι] [DecidableEq W] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
  {s : Budget.Scale} {V : Frame D r t Ω} (H : Execution V s W) (z : Ω)

def Covers := ∀ w, ∀ I ∈ H.acts z w, ∀ i ∈ I.old, ∀ j ∈ I.old,
  t.cost (some i) (some j) ≤ H.metric z w i j

theorem covered (hc : H.Covers z) (w : W) : fitsBook t.cost ((H.setup z).window w) := by
  intro I hI n hn i hi j hj ha
  exact (hc w I hI i hi j hj).trans
    (((H.usable z w I hI).1.2.2 _ (H.support z w I hI)).1 n hn i hi j hj ha)

variable {X : Type} (φ : Finset α → Finset X)

def shifts := Adjustment.correction (H.setup z) D.A φ

variable {H z φ} {o : Ω} {a : ℤ} {f : MeasuredSample.Table X} (hb : H.plan.Payment a)
  (hs : H.Shared z o) (he : Adjustment.table φ f = (V.V o).f)

include hb hs he

theorem shifts_mean (h : V.Positive) (i : Option ι) :
    ((H.plan.setting hb).family h).repPrice o i =
      balanced (V.V o).g i - (H.shifts z φ).mean f i := by
  rw [sub_eq_add_neg, ← sub_eq_iff_eq_add']
  have hn : IsSubmodular (Adjustment.table φ f) := he.symm ▸ (V.V o).submodular
  have ha := Adjustment.change (S := H.setup z) (Competitor.partition_of_perm D (.refl _)).separate
    hn (H.support z) i
  rw [he] at ha
  exact (H.shared_correction z o hb hs h i).trans ha.symm

theorem shifts_bound (hc : H.Covers z) (ho : o ∈ V.ν.support)
    (i : Fin (H.shifts z φ).n) :
    let d := H.shifts z φ
    |d.coeff f i| * t.cost (d.left f i) (d.right f i) ≤ s.p a * V.B o := by
  have hn : IsSubmodular (Adjustment.table φ f) := he.symm ▸ (V.V o).submodular
  refine (controlled t.cost (S := H.setup z)
    (Competitor.partition_of_perm D (.refl _)).separate hn (H.covered z hc) i).trans ?_
  rw [he]
  exact H.shared_budget z o hb hs ho

end
end SFM.BaseField.Execution
