module

public import SFM.PriceTransportAdjustmentLedger
public import SFM.InternalPriceShared

/-!
# The tariff and the signed correction telescope

For a fixed window and instruction, summing the cuts in both directions
recovers exactly the difference of the two coordinate prices. The mean
of the joint policy therefore agrees with the required adjustment, with
the negative orientation used at the final subtraction.
-/

@[expose] public section
namespace SFM.PriceTransport.Adjustment
open Finset Slab SlabSlack MeasuredSample InternalPrice.PilotRoute BaseField
open scoped Classical
noncomputable section

variable {α β ι W : Type} [Fintype W] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (S : Setup α ι W) (A : ι → Finset α) (φ : Finset α → Finset β)

omit [Fintype ι] [DecidableEq ι] in
theorem tariff_eq (f : Table β) :
    tariff A φ (ledger S) f = S.total A (table φ f) := by
  let x (j : S.Address) := (entry S j).weight *
    ((entry S j).radius * (entry S j).cut.volume A (table φ f))
  refine ((Fintype.equivFin S.Address).symm.sum_comp x).trans ?_
  rw [Setup.total, Fintype.sum_sigma]
  refine sum_congr rfl fun w _ => ?_
  let B := S.window w
  rw [Book.bill, measuredBill, ← Book.sum_acts, mul_sum, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j : (B.pilot i).Step, S.p w * _) = S.p w * _
  rw [← mul_sum]
  refine congrArg (S.p w * ·) ?_
  let I := B.instr i
  refine Eq.trans ?_ ((B.pilot i).total A I.pre I.old I.newOrder (table φ) I.perm f)
  exact sum_congr rfl fun j _ => by rw [Pilot.unit,one_mul]; rfl

variable {S A φ} {f : Table β}
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hf : IsSubmodular (table φ f))

include ha hf

omit [Fintype W] in
theorem pilot_change (I : Instruction α ι) {t : ℝ} (ht : I.phase t) (hu : I.old.Nodup)
    (i : Option ι) :
    ∑ j, ((I.pilot t).part A I.pre I.old I.newOrder some none (table φ) j).mean f i =
      Pass.coordinate A I.pre some (table φ f) I.old i -
        Pass.coordinate A I.pre some (table φ f) I.newOrder i := by
  let p := I.pilot t
  have hm : ∀ g ∈ (point f).support, IsSubmodular (table φ g) := by simpa
  have hx := p.mean_actual A I.pre I.old I.newOrder some none (table φ) ha hm (fun _ _ => 0)
    hu I.perm I.tile (I.separates ht) I.stable f (by simp) i
  have hv := p.mix_valid A I.pre I.old I.newOrder some none (table φ) ha hm
  have h := hv.mean (fun j g _ hz k => p.part_zero A I.pre I.old I.newOrder some none
    (table φ) j g hz k) none (fun _ _ => 0) f (by simp) i
  simpa only [Pilot.unit, one_mul] using h.symm.trans hx

theorem change (hs : ∀ w, ∀ I ∈ (S.window w).acts, I.phase ((S.window w).time I))
    (i : Option ι) :
    -(correction S A φ).mean f i =
      ∑ w, S.p w * ((S.window w).acts.map fun I =>
        Pass.coordinate A I.pre some (table φ f) I.newOrder i -
          Pass.coordinate A I.pre some (table φ f) I.old i).sum := by
  let x (j : S.Address) := (entry S j).weight * (parts A φ (entry S) j).mean f i
  have hm : (correction S A φ).mean f i = ∑ j, x j :=
    (mean ha hf (ledger_ok S) i).trans ((Fintype.equivFin S.Address).symm.sum_comp x)
  rw [hm, Fintype.sum_sigma, ← sum_neg_distrib]
  refine sum_congr rfl fun w _ => ?_
  let B := S.window w
  rw [← Book.sum_acts, mul_sum, Fintype.sum_sigma, ← sum_neg_distrib]
  refine sum_congr rfl fun i' _ => ?_
  let I := B.instr i'
  let t := B.time I
  change -(∑ j : (I.pilot t).Step, S.p w *
    ((I.pilot t).part A I.pre I.old I.newOrder some none (table φ) j).mean f i) = _
  rw [← mul_sum, pilot_change ha hf I (hs w _ (B.acts.get_mem i'))
    ((S.legal w).distinct I (B.acts.get_mem i')), ← mul_neg, neg_sub]

end
end SFM.PriceTransport.Adjustment
