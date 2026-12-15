module

public import SFM.MeasuredSampleVisit
public import SFM.RestrictionAuditSetupOffer

/-!
# A single bank and price experiment

A public first stamp names a bank. Its common history supports a
single chosen second policy even if the first policy has many
terminal paths producing that stamp. The final output carries both
stamps and a measured price for the selected series.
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


def image := B.bankImage V.N V.L V.R V.k V.H

def record (e : Setup.Stamp β) := B.bankRecord V.N V.L V.R V.k e
def common (e : Setup.Stamp β) := B.commonHistory V.N V.L V.R V.k V.H e

def first (v : Goal β (Setup.Stamp β)) := Setup.issue V.image v

def second (e : Setup.Stamp β) : Setup.Offer β (Setup.Stamp β) :=
  let p := V.schedule (V.record e)
  ⟨A.accepts p,Setup.Stamp.cost,A.lottery p (V.common e)⟩

def issue (v : Goal β (Setup.Stamp β)) :=
  (V.first v).chain V.image V.second

def passes (f : Table β) (z : Setup.Stamp β × Setup.Stamp β) :=
  V.Good f (V.record z.1) z.2

structure Primed (h : History β) (q b : ℕ) (v : Goal β (Setup.Stamp β)) : Prop where
  physical : V.base ⊆ h.toFinset
  timed : Timed h q b (Ticket (Setup.accept V.image)) v

variable {V}

theorem common_stored (hs : Setup.accept V.image h e) :
    V.Stored (V.common e) (V.record e) :=
  ⟨B.common_initial _ _ _ _ _ _, common_banked hs⟩

theorem common_ok (hs : Setup.accept V.image h e) (f : Table β) :
    V.Accurate f (V.record e) = Setup.hit f e :=
  (B.bankRecord_ok hs).2.2 f

theorem Valid.second_timed (hv : V.Valid) (hp : V.base ⊆ h.toFinset)
    (hs : Setup.accept V.image h e) :
    Timed h V.calls V.bits (Ticket (V.second e).ready) (V.second e).result :=
  (hv.installation (common_stored hs)).timed.extend (common_le hp hs)

theorem issued (hz : (V.issue v).ready l z) :
    Setup.accept V.image l z.1 ∧
    A.accepts (V.schedule (V.record z.1)) l z.2 ∧ (V.issue v).charge z = z.2.cost :=
  Setup.Offer.chain_ready (A := V.first v) (B := V.second)
    (fun _ _ hs => hs.1) hz

theorem issued_ready (hp : V.base ⊆ l.toFinset) (hz : (V.issue v).ready l z) :
    V.Ready l (V.record z.1) z.2 :=
  ⟨⟨hp,(B.bankRecord_ok (issued hz).1).1⟩,(issued hz).2.1⟩

theorem Valid.issue_measured (hv : V.Valid) (hz : (V.issue v).ready l z) :
    Measured l ((V.issue v).charge z) := by
  obtain ⟨_,hs,he⟩ := issued hz
  obtain ⟨_,hp,hprice,_⟩ := unpack hs
  rw [he,← hprice]
  exact hp.measured hv.rate

theorem Primed.tickets (hs : V.Primed h q b v) (hv : V.Valid) :
    Timed h (q + V.calls) (b + V.bits) (Ticket (V.issue v).ready) (V.issue v).result := by
  refine Setup.Offer.chain_timed (A := V.first v) (B := V.second) hs.timed
    (fun _ _ hx => hx.1) ?_
  intro l hl _ hz
  exact hv.second_timed (fun _ hx =>
    List.mem_toFinset.mpr (hl (List.mem_toFinset.mp (hs.physical hx)))) hz

theorem Primed.joint (hs : V.Primed h q b v) (hv : V.Valid) :
    Timed h (q + V.calls) (b + V.bits) (V.issue v).decoder (V.issue v).joint :=
  (V.issue v).timed (hs.tickets hv) (fun _ _ => hv.issue_measured)

end
end SFM.PriceTransport.Model.Visit
