module

public import SFM.MeasuredSampleVisitBatch
public import SFM.RestrictionAuditSetupMeasured

/-!
# Physical tickets for an actual visit

Buying the deterministic addresses, reusing or replacing the bank and
installing the price ticket take place in one policy. Its paid cap
is exact also on rows on which transport accuracy is unnecessary.
-/

@[expose] public section
namespace SFM.PriceTransport.Model.Visit
open Finset MeasuredSample MeasuredSample.Mesh.Bin RestrictionAudit FiniteMenu Kernels
open scoped Classical
noncomputable section

variable {n : ℕ} {α γ ι κ Z Ω : Type} [Fintype α] [Fintype ι] [Fintype κ] [Fintype Z]
    [DecidableEq α] [DecidableEq ι] [DecidableEq κ] [LinearOrder γ]
    {A : Model α (Fin n) γ ι Z} {B : Model α (Fin n) γ κ Z}
    (V : Visit B A)
    {h l : History (Fin n)} {W : Finset (Finset (Fin n))} {a : Option (B.Bank V.N)}
    {x : Ω → {f : Table (Fin n) // IsSubmodular f}} {ν : SlabSlack.Law Ω}
    {M : Global n}

def guard (x : Ω → {f : Table (Fin n) // IsSubmodular f}) (relevant : Ω → Prop)
    (i : Ω) (z : Output (Fin n)) := relevant i → V.passes (x i).val z

structure Receipt (W : Finset (Finset (Fin n))) (M : Global n) (l : History (Fin n))
    (z : Output (Fin n) × Form (Finset (Fin n))) : Prop where
  paid : W ⊆ l.toFinset
  ready : V.Ready l (V.record z.1.1) z.1.2
  form : z.2 ∈ M.measured
  available : z.2.Supported l

variable {V}
    {z : Output (Fin n) × Form (Finset (Fin n))} {relevant : Ω → Prop}

theorem receipt (hz : (V.batch h W a).paidAt id none M.measured l z) :
    V.Receipt W M l z ∧ (V.batch h W a).charge z.1 = z.1.2.cost := by
  obtain ⟨hc,hs,k,hk,_,ht⟩ := hz
  obtain ⟨hw,hr,he⟩ := batch_ready (V := V) (h := h) (W := W) (a := a)
    (Ticket.get (Ticket.extend ht (l := l) (fun {_} hx => hk _ hx)))
  exact ⟨⟨hw,hr,hc,hs⟩,he⟩

theorem receipt_ok {i : Ω} (he : (V.batch h W a).charge z.1 = z.1.2.cost)
    (hz : V.guard x relevant i z.1 ∧
      z.2.eval (x i).val = (V.batch h W a).charge z.1 (localTable id none (x i).val)) :
    (relevant i → V.Good (x i).val (V.record z.1.1) z.1.2) ∧
      z.2.eval (x i).val = z.1.2.cost (x i).val :=
  ⟨hz.1,by simpa only [local_none,Function.comp_id,he] using hz.2⟩

variable (hv : V.Valid) (u : Rate κ V.m V.L V.J V.C) (hs : V.paidBefore h a)
include hv u hs

theorem Valid.batch_reader
    (C : Finset (Setup.Offer (Fin n) (Output (Fin n)))) (Q B' : ℕ)
    (hc : V.batch h W a ∈ C) (hq : V.charge h W a ≤ Q) (hb : V.lengthBits a ≤ B')
    (ha : Setup.Offer.height C Q B' n ≤ M.bound)
    (r : Menu.Signs M.I) (hr : ∀ i ∈ ν.support, observe M.target (x i).val h = r) :
    Nonempty ((V.batch h W a).Reader ν x id none h M.measured M.target
      (V.charge h W a) (V.lengthBits a)) :=
  Setup.Offer.measured_reader C Q B' M (hv.batch_timed u hs W) hc hq hb ha
    (fun _ hw => hw) offset_free r hr (fun i _ => by
      simpa only [local_none,Function.comp_id] using (x i).property)

theorem Valid.batch_failure
    (D : (V.batch h W a).Reader ν x id none h M.measured M.target
      (V.charge h W a) (V.lengthBits a))
    {i : Ω} (hi : i ∈ ν.support) {δ : ℝ} (hn : 0 ≤ δ) (hd : V.error + V.exposure a ≤ δ)
    (hg : relevant i → V.accurateBefore (x i).val a) :
    (V.batch h W a).result (localTable id none (x i).val) (miss (V.guard x relevant i)) ≤ δ := by
  by_cases he : relevant i
  · have hx : V.guard x relevant i = V.passes (x i).val :=
      funext fun _ => propext ⟨fun hw => hw he,fun hw _ => hw⟩
    rw [hx,local_none,Function.comp_id]
    exact (hv.batch_error u hs W (x i).property (hg he)).trans hd
  · have hz : (V.batch h W a).result (localTable id none (x i).val) (fun _ => 0) = 0 :=
      (D.payoff i hi (fun _ => 0)).symm.trans (payoff_const _ _ 0 _)
    refine le_trans (le_of_eq (Eq.trans ?_ hz)) hn
    exact congrArg ((V.batch h W a).result _) (funext fun z => by simp [miss,guard,he])

end
end SFM.PriceTransport.Model.Visit
