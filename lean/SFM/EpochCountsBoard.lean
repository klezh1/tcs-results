module

public import SFM.CenterUpdateMark
public import SFM.PriorBoard

/-!
# The public match and marking registers on a control board

Start each epoch with its ordinary birth law and empty lists. An
ordinary check extends the support ledger. At a completed sweep the
same extension also updates the four mark matchings and the set of
marked labels. These steps use only the stored and current row laws.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement Resample RestrictionAudit
open EpochCounts (Grid Ledger)
open Ticks.History (matchingFactor)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}
  {s : Scale} {D : Grid s n} {g : Ground n}

def roster (u : Node T ι H) : Finset (Index n) :=
  match u.data.stage with
  | .setup g => EpochCounts.Ground.active g
  | _ => ∅

def check (u : Node T ι H) : Prop :=
  match u.data.stage with
  | .work .. => True
  | _ => False

theorem roster_excludes (u : Node T ι H) (b : Bool) : Sum.inl b ∉ roster u := by
  unfold roster
  cases u.data.stage <;> simp [EpochCounts.Ground.fixed]

structure Frozen (s : Scale) {n : ℕ} (D : Grid s n) (ι : Type) [Fintype ι]
    (g : Ground n) where
  μ : Law ι
  ledger : Ledger (Index n) D.Radius
  sheet : EpochCounts.Marking.Sheet (Index n)
  old : Finset (Index g.size)

namespace Frozen
variable [Fintype ι] (F : Frozen s D ι g) (X : ι → SetAt n)

def start (s : Scale) (D : Grid s n) (g : Ground n) (μ : Law ι) : Frozen s D ι g :=
  ⟨μ,Ledger.empty,.start,∅⟩

/-- The ordinary checks made once at setup. -/
structure Open : Prop where
  hn : 2 ≤ n
  scale : s.n = (n : ℝ)
  poly : (matchingFactor n : ℝ)^4 ≤ s.p 1
  separated : (EpochCounts.Ground.names g).separated (bits X) F.μ s

def epoch (b : ℕ) (h : F.Open X) : CenterUpdate.Host.Epoch s n (Index g.size) (Index n) ι where
  B := EpochCounts.Ground.names g
  X := bits X
  μ := F.μ
  D := D
  birth := b
  low _ := rfl
  high _ := rfl
  hn := h.hn
  scale := h.scale
  card := by rw [EpochCounts.Ground.card]; exact Nat.add_le_add_right g.size_le 2
  poly := h.poly
  separated := h.separated

def ordinary (b t : ℕ) (ν : Law ι) : Frozen s D ι g :=
  {F with ledger := (EpochCounts.Ground.names g).after (bits X) F.μ ν D F.ledger b t}

def Valid (t : ℕ) := F.ledger.Valid t ∧ CenterUpdate.Host.Avoids F.ledger (.inl true)

theorem valid_start (μ : Law ι) (t : ℕ) : (start s D g μ).Valid t :=
  ⟨by simp [start,Ledger.Valid,Ledger.empty,EpochCounts.Selection.Compatible],
    CenterUpdate.Host.avoids_empty _⟩

theorem valid_later {t u : ℕ} (hv : F.Valid t) (htu : t ≤ u) : F.Valid u :=
  ⟨fun k => ⟨(hv.1 k).1,fun p hp => ((hv.1 k).2 p hp).trans_le htu⟩,hv.2⟩

theorem valid_ordinary {t : ℕ} (hv : F.Valid t) (b : ℕ) (ν : Law ι) :
    (F.ordinary X b t ν).Valid (t+1) := by
  refine ⟨F.ledger.next hv.1 _ _ _ _ ,hv.2.next _ _ _ _ ?_⟩
  rintro z h
  cases h
  exact EpochCounts.Ground.fixed g true

variable (b t : ℕ) (ν : Law ι) (G : ι → Prop)

/-- Local tests made only after the graph sweep and before measuring
the current mark count. -/
structure Live : Prop where
  valid : F.Valid t
  live : ((EpochCounts.Ground.names g).now (bits X) F.μ ν D F.ledger b t).Live t
  mass : 1 - prob ν.p G ≤ s.p (-31360000)
  half : 1/2 ≤ prob ν.p G
  fresh : ((EpochCounts.Ground.names g).first (bits X) F.μ).Fresh
    ((EpochCounts.Ground.names g).visit (bits X) ν G half) (s.p (-4))
  floor : ((EpochCounts.Ground.names g).visit (bits X) ν G half).Floor s

variable (h : F.Open X) (v : F.Live X b t ν G)

def row : (F.epoch X b h).Row :=
  ⟨ν,G,t,F.ledger,v.valid.1,v.live,v.mass,v.half,v.fresh,v.floor⟩

def mark : Frozen s D ι g :=
  let R := F.row X b t ν G h v
  {F.ordinary X b t ν with sheet := (R.host F.sheet).update, old := R.marks F.sheet F.old}

theorem valid_mark : (F.mark X b t ν G h v).Valid (t+1) :=
  F.valid_ordinary X v.valid b ν

include h in
theorem opened : (F.ordinary X b t ν).Open X := ⟨h.hn,h.scale,h.poly,h.separated⟩

theorem marked : (F.mark X b t ν G h v).Open X := ⟨h.hn,h.scale,h.poly,h.separated⟩

theorem free_hi : (F.epoch X b h).B.hi ∉ (F.epoch X b h).B.free :=
  by simp [epoch,EpochCounts.Ground.names,EpochCounts.Ground.free]

theorem initial_watch :
    (F.epoch X b h).Watch (F.row X b t ν G h v) (F.row X b t ν G h v)
      (F.mark X b t ν G h v).old :=
  (F.row X b t ν G h v).initial_watch F.sheet F.old (F.free_hi X b h) v.valid.2

end Frozen
end
end SFM.Prior.Control
