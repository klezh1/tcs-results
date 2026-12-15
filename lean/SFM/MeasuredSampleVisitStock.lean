module

public import SFM.MeasuredSampleVisitBatch
public import SFM.RestrictionAuditSetupUniversal

/-!
# A finite family containing every transport installation

The catalogue includes either a fresh calibration or an existing
bank stamp. It ranges over integer query, signal and risk counts,
not the real geometry defining the trial. The chosen phase laws are
already rounded to a finite family.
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


structure Small (M : ℕ) : Prop where
  bankCalls : V.bankCalls ≤ M
  bankBits : V.bankBits ≤ M
  bankGroups : B.namesCharge V.N (Rows.cardinal Z) ≤ M
  queries : V.queries ≤ M
  signals : V.signals ≤ M
  groups : perPhase α Z V.N V.U.card V.d V.c (Rows.cardinal Z) ≤ M
  phases : V.μ.support.card ≤ M

def secondStock := Setup.guarded V.E V.P V.K V.L V.R V.k V.J V.N V.B₀ β ι
  (Setup.bank V.L V.R V.k V.H β)

variable {M : ℕ} {D : Finset (Setup.Stamp β)}

def bounded {X : Type} (M : ℕ) (F : ℕ → ℕ → ℕ → Finset X) :=
  univ.biUnion fun x : Fin (M+1) × Fin (M+1) × Fin (M+1) => F x.1 x.2.1 x.2.2

theorem mem_bounded {X : Type} {x : X} {d : ℕ} (F : ℕ → ℕ → ℕ → Finset X)
    (hq : q ≤ M) (hb : b ≤ M) (hd : d ≤ M) (hx : x ∈ F q b d) :
    x ∈ bounded M F :=
  mem_biUnion.mpr ⟨(⟨q,Nat.lt_succ_of_le hq⟩,⟨b,Nat.lt_succ_of_le hb⟩,
    ⟨d,Nat.lt_succ_of_le hd⟩),mem_univ _,hx⟩

def primary (C : Finset (Setup.Stamp β)) (M : ℕ) (δ : ℝ) :=
  bounded M (fun q b d => Setup.plain C q b (d * δ)) ∪
    Setup.offers C (C.image fun e => fun _ g => g e)

def secondary (D : Finset (Setup.Stamp β)) (M r : ℕ) (δ : ℝ) :=
  bounded M (fun q b d => Setup.offers D (Setup.experiments D M q b r (d * δ)))

def catalogue (C D : Finset (Setup.Stamp β)) (M r : ℕ) (δ : ℝ) :=
  univ.biUnion fun U : Finset (Finset β) =>
    (Setup.Offer.chains (primary C M δ) C (secondary D M r δ)).image (purchases β U)

variable {V} {W : Finset (Finset β)} {a : Option (B.Bank V.N)}

theorem first_mem (hv : V.Valid) (hm : V.Small M) (hs : V.paidBefore h a)
    (W : Finset (Finset β)) :
    V.first (V.initial h W a) ∈
      primary (bankStock β V.L V.R V.k V.H) M ((V.m : ℝ)^(-V.C)) := by
  have hsub := B.bankImage_sub V.N V.L V.R V.k V.H
  cases a with
  | none =>
    exact mem_union_left _ (mem_bounded _ hm.bankCalls hm.bankBits hm.bankGroups
      (Setup.plain_mem hsub (V.funded h W).toFinset _ _ _))
  | some a =>
    have he := Ticket.get ((show V.Stored h a from hs).code hv)
    exact mem_union_right _ (Setup.issue_mem hsub
      (mem_image.mpr ⟨V.stamp a,hsub he.1,rfl⟩))

theorem second_mem (hm : V.Small M) (hd : V.secondStock ⊆ D) (e : Setup.Stamp β) :
    V.second e ∈ secondary D M V.r ((V.m : ℝ)^(-V.C)) := by
  let p := V.schedule (V.record e)
  refine mem_bounded (fun q b d => Setup.offers D (Setup.experiments D M q b V.r
    (d * ((V.m : ℝ)^(-V.C))))) hm.queries hm.signals hm.groups ?_
  exact Setup.selected_sub_mem (C := p.stock) (E := A.archivePaid p)
    (P := A.condition p) (c := A.price p) (μ := p.μ) (h := V.common e)
    (q := p.q) (b := p.b) (r := p.r) (δ := p.δ) hd hm.phases

theorem batch_mem (hv : V.Valid) (hm : V.Small M) (hd : V.secondStock ⊆ D)
    (hs : V.paidBefore h a) (W : Finset (Finset β)) :
    V.batch h W a ∈ catalogue (bankStock β V.L V.R V.k V.H)
      D M V.r ((V.m : ℝ)^(-V.C)) :=
  mem_biUnion.mpr ⟨V.required W,mem_univ _,mem_image.mpr ⟨_,
    Setup.Offer.chain_mem (first_mem hv hm hs W) (B.bankImage_sub _ _ _ _ _)
      (fun e _ => second_mem hm hd e),rfl⟩⟩

end
end SFM.PriceTransport.Model.Visit
