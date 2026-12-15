module

public import SFM.MeasuredSampleVisitStart
public import SFM.RestrictionAuditSetupUniform

/-!
# Deterministic physical purchases and adaptive transport in one experiment

A none input installs a fresh bank. A supplied bank is reused and
only its already certified tables are relevant. The same program
first buys any remaining deterministic addresses requested for the
other observations. The payment condition is enforced on all leaves.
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


abbrev Output (β : Type) := Setup.Stamp β × Setup.Stamp β

def required (W : Finset (Finset β)) := V.base ∪ W
def funded (h : History β) (W : Finset (Finset β)) := Repair.extend h (V.required W)

def initial (h : History β) (W : Finset (Finset β)) : Option (B.Bank V.N) → Goal β (Setup.Stamp β)
  | none => V.install (V.funded h W)
  | some a => V.reuse a

def bankQ : Option (B.Bank V.N) → ℕ
  | none => V.bankCalls
  | some _ => 0

def bankB : Option (B.Bank V.N) → ℕ
  | none => V.bankBits
  | some _ => 0

def exposure : Option (B.Bank V.N) → ℝ
  | none => V.bankError
  | some _ => 0

def paidBefore (h : History β) : Option (B.Bank V.N) → Prop
  | none => True
  | some a => V.Stored h a

def accurateBefore (f : Table β) : Option (B.Bank V.N) → Prop
  | none => True
  | some a => V.Accurate f a

def charge (h : History β) (W : Finset (Finset β)) (a : Option (B.Bank V.N)) :=
  (Repair.fresh h (V.required W)).length + V.bankQ a + V.calls

def lengthBits (a : Option (B.Bank V.N)) := V.bankB a + V.bits

def purchases (β : Type) [DecidableEq β] (U : Finset (Finset β))
    (p : Setup.Offer β (Output β)) : Setup.Offer β (Output β) :=
  { p with ready := fun l z => U ⊆ l.toFinset ∧ p.ready l z }

def batch (h : History β) (W : Finset (Finset β)) (a : Option (B.Bank V.N)) :=
  purchases β (V.required W) (V.issue (V.initial h W a))

variable {V} {W : Finset (Finset β)} {a : Option (B.Bank V.N)}

theorem existing (V : Visit B A) (h : History β) (W : Finset (Finset β)) :
    h ⊆ V.funded h W :=
  fun _ hx => mem_extend.mpr (Or.inr hx)

theorem funded_base (V : Visit B A) (h : History β) (W : Finset (Finset β)) :
    V.base ⊆ (V.funded h W).toFinset :=
  subset_union_left.trans (extend_contains h _)

theorem batch_ready (hz : (V.batch h W a).ready l z) :
    W ⊆ l.toFinset ∧ V.Ready l (V.record z.1) z.2 ∧ (V.batch h W a).charge z = z.2.cost :=
  ⟨subset_union_right.trans hz.1, issued_ready (subset_union_left.trans hz.1) hz.2,
    (issued hz.2).2.2⟩

variable (hv : V.Valid) (u : Rate κ V.m V.L V.J V.C) (hs : V.paidBefore h a)
include hv u hs

theorem Valid.primed (W : Finset (Finset β)) :
    V.Primed (V.funded h W) (V.bankQ a) (V.bankB a) (V.initial h W a) := by
  cases a with
  | none => exact hv.install u (V.funded_base h W)
  | some a => exact ((show V.Stored h a from hs).mono (V.existing h W)).reuse hv

theorem Valid.batch_timed (W : Finset (Finset β)) :
    Timed h (V.charge h W a) (V.lengthBits a) (V.batch h W a).decoder (V.batch h W a).joint := by
  have ht := (hv.primed u hs W).tickets hv
  have ht' : Timed (V.funded h W) (V.bankQ a + V.calls) (V.lengthBits a)
      (Ticket (V.batch h W a).ready) (V.batch h W a).result := by
    refine Ticket.map ht id ?_
    intro l hl y hy
    exact ⟨fun _ hx => List.mem_toFinset.mpr (hl (mem_extend.mpr (Or.inl hx))),hy⟩
  have hh := (V.batch h W a).timed ht' (fun _ _ hy => hv.issue_measured hy.2)
  refine (timed_batch (V.required W) hh).mono ?_ le_rfl
  unfold charge
  omega

theorem Valid.batch_error (W : Finset (Finset β)) (hf : IsSubmodular f)
    (hg : V.accurateBefore f a) :
    (V.batch h W a).result f (miss (V.passes f)) ≤ V.error + V.exposure a := by
  cases a with
  | none => exact hv.install_error u (V.funded_base h W) hf
  | some a =>
    exact ((show V.Stored h a from hs).reuse_error hv hf hg).trans_eq (add_zero _).symm

end
end SFM.PriceTransport.Model.Visit
