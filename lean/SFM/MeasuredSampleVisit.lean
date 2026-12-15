module

public import SFM.MeasuredSampleAtlasFootprint
public import SFM.PriceTransportRefresh

/-!
# A serviceable transport record at a current visit

The bank belongs to the original installation B. The price stamp
belongs to the current model A, whose quotient type can differ.
Readiness is a public property of the paid history. Correctness
is asserted only for still relevant tables. The persistent part is
the bank and its one original calibration event.
-/

@[expose] public section
namespace SFM.PriceTransport.Model

open Finset MeasuredSample RestrictionAudit Repair Repair.Phases.Scores
open MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

variable {α β γ ι κ Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [DecidableEq κ] [LinearOrder γ]

structure Visit (B : Model α β γ κ Z) (A : Model α β γ ι Z) where
  U : Finset α
  d : ℕ
  c : ℕ
  E : Finset (α ↪ γ)
  P : ℕ
  K : ℕ
  H : ℕ
  m : ℕ
  N : ℕ
  L : ℕ
  R : ℕ
  k : ℕ
  J : ℕ
  B₀ : ℕ
  r : ℕ
  C : ℝ
  μ : SlabSlack.Law ℝ
  D : ι → ι → ℝ
  C₀ : ℝ
  L₀ : ℝ

namespace Visit

variable {A : Model α β γ ι Z} {B : Model α β γ κ Z}
    (V : Visit B A)

def schedule (a : B.Bank V.N) := A.schedule B V.U V.d V.c V.E V.P V.K V.H
  V.m V.N V.L V.R V.k V.J V.B₀ V.r V.C V.μ a

def queries := perPhase α Z V.N V.U.card V.d V.c (maxSetup V.L V.R V.k (Rows.cardinal Z))
def signals := perPhase α Z V.N V.U.card V.d V.c
  (maxSetupBits V.m V.L V.R V.k (Rows.cardinal Z))
def risk := perPhase α Z V.N V.U.card V.d V.c (Rows.cardinal Z) * (V.m : ℝ)^(-V.C)

def calls := (V.r+1) * V.queries
def bits := (V.r+1) * (V.signals + V.μ.support.card)
def error := ((V.r : ℝ)+1)*V.risk + (1/2:ℝ)^(V.r+1)

def bankCalls := B.namesCharge V.N (maxSetup V.L V.R V.k (Rows.cardinal Z))
def bankBits := B.namesCharge V.N (maxSetupBits V.m V.L V.R V.k (Rows.cardinal Z))
def bankError := B.namesCharge V.N (Rows.cardinal Z) * (V.m : ℝ)^(-V.C)

def base := B.initialBook V.N

structure Valid : Prop where
  changes : B.Changes A V.U V.d
  ticks : A.step * (2^V.N : ℕ) ≤ 4 * V.c
  rate : Rate ι V.m V.L V.J V.C
  repetitions : 16 ≤ V.R
  median : (V.L : ℝ)*V.C ≤ V.k
  priority : A.priority ∈ V.E
  top : A.top ≤ V.P
  keys : Fintype.card (Signs Z) * (2 * 2^V.N) ≤ V.K
  size : Fintype.card κ ≤ V.H
  phases : Mesh.Phases V.μ A.fields V.N
  small : V.risk ≤ 1/4
  geometry : Mesh.Geometry V.D A.radii A.fields V.C₀ V.L₀

structure Stored (h : History β) (a : B.Bank V.N) : Prop where
  physical : V.base ⊆ h.toFinset
  bank : B.Banked V.N V.L V.R V.k h a

def Accurate (f : Table β) (a : B.Bank V.N) := B.Accurate V.N V.L f a

structure Ready (h : History β) (a : B.Bank V.N) (s : Setup.Stamp β) : Prop where
  stored : V.Stored h a
  accepts : A.accepts (V.schedule a) h s

structure Good (f : Table β) (a : B.Bank V.N) (s : Setup.Stamp β) : Prop where
  bank : V.Accurate f a
  success : A.successful (V.schedule a) V.D V.L₀ f s

variable {V} {h l : History β} {a : B.Bank V.N} {s : Setup.Stamp β} {f : Table β}

theorem Stored.mono (hs : V.Stored h a) (hl : h ⊆ l) : V.Stored l a :=
  ⟨fun _ hx => List.mem_toFinset.mpr (hl (List.mem_toFinset.mp (hs.physical hx))),
    hs.bank.mono hl⟩

theorem Valid.installation (hv : V.Valid) (hs : V.Stored h a) :
    A.Installation (V.schedule a) h :=
  hv.changes.installation hs.bank hs.physical hv.ticks hv.rate hv.repetitions hv.median
    hv.priority hv.top hv.keys hv.size hv.phases hv.small

theorem Ready.mono (hs : V.Ready h a s) (hl : h ⊆ l) : V.Ready l a s := by
  let p := V.schedule a
  have hsub := Setup.available_sub p.μ (A.archivePaid p) (A.condition p) (A.price p) p.stock
  have hx := hsub hs.accepts.1
  obtain ⟨_,y,hy⟩ := mem_filter.mp hx
  have hp := hs.accepts.2
  refine ⟨hs.stored.mono hl,hs.accepts.1,?_⟩
  rw [← hy] at hp ⊢
  exact Setup.permits_iff.mpr (Ticket.extend (Setup.permits_iff.mp hp) hl)

theorem Good.hit (hg : V.Good f a s) :
    Setup.hit f s ∧ s.cost f ≤ A.ceiling (V.schedule a) V.D V.L₀ f :=
  hg.success hg.bank

theorem Good.correct (hg : V.Good f a s) (hs : V.Ready h a s) :
    let p := V.schedule a
    A.Correct V.N V.L (A.records p s).1 f (A.records p s).2 :=
  ((unpack hs.accepts).2.2.2 f).mpr hg.hit.1 hg.bank

theorem Ready.measured (hs : V.Ready h a s) (hv : V.Valid) :
    Measured h s.cost := by
  obtain ⟨_,hp,he,_⟩ := unpack hs.accepts
  rw [← he]
  exact hp.measured hv.rate

end Visit
end
end SFM.PriceTransport.Model
