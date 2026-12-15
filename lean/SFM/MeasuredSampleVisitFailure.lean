module

public import SFM.MeasuredSampleVisitIssue

/-!
# A single failure estimate on each relevant table

The first-stage risk pays for the bank only once. The second-stage
risk is conditional on the old bank, even when many public paths
could have returned that bank. No union over possible histories
or public stamps is taken.
-/

@[expose] public section
namespace SFM.PriceTransport.Model.Visit

open Finset MeasuredSample RestrictionAudit Repair Repair.Phases.Scores
open MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

variable {α β γ ι κ Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [DecidableEq κ] [LinearOrder γ]
    {A : Model α β γ ι Z} {B : Model α β γ κ Z}
    (V : Visit B A)
    {h l : History β} {q b : ℕ} {v : Goal β (Setup.Stamp β)} {f : Table β}
    {e : Setup.Stamp β} {z : Setup.Stamp β × Setup.Stamp β}


variable {V} {δ : ℝ}

theorem Valid.second_failure (hv : V.Valid) (hs : Setup.accept V.image h e)
    (hf : IsSubmodular f) :
    (V.second e).result f (fun y => miss (V.passes f) (e,y)) ≤
      miss (Setup.hit f) e + V.error := by
  let p := V.schedule (V.record e)
  have hi := hv.installation (common_stored hs)
  have ht := Ticket.expectation hi.timed hf
  have hc : (V.second e).result f (fun y => miss (V.passes f) (e,y)) ≤
      (V.second e).result f (fun y =>
        miss (Setup.hit f) e + miss (A.successful p V.D V.L₀ f) y) := by
    refine ht.mono ?_
    intro y _
    suffices he : V.passes f (e,y) ↔ Setup.hit f e ∧ A.successful p V.D V.L₀ f y by
      unfold miss
      rw [propext he]
      split_ifs <;> norm_num
      grind
    exact ⟨fun hg => ⟨(common_ok hs f).mp hg.bank,hg.success⟩,
      fun hx => ⟨(common_ok hs f).mpr hx.1,hx.2⟩⟩
  refine hc.trans ?_
  change A.lottery p (V.common e) f (fun y =>
    miss (Setup.hit f) e + miss (A.successful p V.D V.L₀ f) y) ≤ _
  rw [ht.add,ht.const]
  exact add_le_add le_rfl (hi.error hv.geometry hf)

theorem Primed.failure (hs : V.Primed h q b v) (hv : V.Valid) (hf : IsSubmodular f)
    (ha : v f (miss (Setup.hit f)) ≤ δ) :
    (V.issue v).result f (miss (V.passes f)) ≤ V.error + δ := by
  have ht := Ticket.expectation hs.timed hf
  calc
    _ ≤ v f (fun e => miss (Setup.hit f) e + V.error) := by
      refine ht.mono ?_
      rintro e ⟨l,he⟩
      rw [Setup.Offer.keep_eq V.second (Ticket.get he).1]
      exact hv.second_failure (Ticket.get he) hf
    _ ≤ _ := by rw [ht.add,ht.const,add_comm]; exact add_le_add le_rfl ha

end
end SFM.PriceTransport.Model.Visit
