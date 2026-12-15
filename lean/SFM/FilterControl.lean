module

public import SFM.FilterCleanup
public import SFM.RestrictionAuditStable
public import SFM.RestrictionAuditFresh

/-!
# A public step of the retained epoch

The retained-mass guard precedes every conditional distance test.
A failed guard still refreshes the graph once, using the unnormalized
joint table. That last sweep drops no further rows. A successful guard
allows one conditional identification or one graph sweep.
-/

@[expose] public section
namespace SFM.FilterSweep.Control
open Finset Movement Resample Budget RestrictionAudit
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {g : Ground n}
    (Y : ι → Finset (Fin n)) (s : Scale) (μ ν : Law ι)
    (E : Epoch g ι) (P : Store (Index n) n)

def graph := (FilterSweep.sweep (bits Y) ν E.keep μ P).next

def filtered := E.shrink (within (bits Y) s (graph Y μ ν E P))

inductive Tick
  | expired (fail : ¬E.admitted ν s)
  | merge (pass : E.admitted ν s) (m : Ground.Move E.live) (cheap : E.Cheap Y m ν s)
  | update (pass : E.admitted ν s) (stable : E.Stable Y ν s)
      (changed : (filtered Y s μ ν E P).keep ≠ E.keep)
  | finish (pass : E.admitted ν s) (stable : E.Stable Y ν s)
      (same : (filtered Y s μ ν E P).keep = E.keep)

def step : Tick Y s μ ν E P :=
  if ha : E.admitted ν s then
    if ht : E.Stable Y ν s then
      if hk : (filtered Y s μ ν E P).keep = E.keep then .finish ha ht hk
      else .update ha ht hk
    else
      let m := (E.conditional Y ν s ha).resolve_left ht
      .merge ha m.choose m.choose_spec
  else .expired ha

namespace Tick
variable {Y s μ ν E P} (K : Tick Y s μ ν E P)

def epoch : Epoch g ι :=
  match K with
  | .merge _ m _ => E.next Y m
  | .update .. => filtered Y s μ ν E P
  | _ => E

def store :=
  match K with
  | .merge .. => P
  | _ => graph Y μ ν E P

def move : Option (Index n × Index n) :=
  match K with
  | .merge _ m _ => some (g.origin m.edge.1, g.origin m.edge.2)
  | _ => none

def sweep : Prop := K.move = none

def continues : Prop :=
  match K with
  | .merge .. | .update .. => True
  | _ => False

theorem store_eq : K.store = if K.sweep then graph Y μ ν E P else P := by
  cases K <;> simp [store, sweep, move]

theorem emits : g.emits E.live K.epoch.live K.move := by
  cases K with
  | merge _ m _ => exact ⟨m, rfl, rfl⟩
  | _ => rfl

theorem retained (i : ι) (hi : K.epoch.keep i) : E.keep i := by
  cases K with
  | merge | update => exact hi.1
  | _ => exact hi

theorem valid {w : ι → ℝ} (h : E.Valid Y w) : K.epoch.Valid Y w := by
  cases K with
  | merge _ m _ => exact E.next_valid Y m h
  | update => exact E.shrink_valid Y h _
  | _ => exact h

theorem support {w : ι → ℝ} (h : E.Valid Y w) (hg : g.Valid w Y)
    (i : ι) (hi : 0 < w i) (hk : K.epoch.keep i) :
    Retains K.epoch.restriction.labels (Y i) :=
  (K.valid h).retains K.epoch Y hg i hi hk

theorem exited (h : ¬K.continues) :
    K.sweep ∧ K.epoch = E ∧ (¬E.admitted ν s ∨
      E.admitted ν s ∧ E.Stable Y ν s ∧
      Ready (bits Y) s μ ν (⟨K.store, E.keep⟩ : Visit (Index n) ι n)) := by
  cases K with
  | expired fail => exact ⟨rfl, rfl, .inl fail⟩
  | merge | update => exact (h trivial).elim
  | finish pass stable same =>
    refine ⟨rfl, rfl, .inr ⟨pass, stable, ?_⟩⟩
    let v : Visit (Index n) ι n := ⟨P, E.keep⟩
    have he : (advance (bits Y) s μ ν v).keep = v.keep := same
    have hd := done (bits Y) s μ ν v he
    have hv : advance (bits Y) s μ ν v =
        (⟨graph Y μ ν E P, E.keep⟩ : Visit (Index n) ι n) := by
      exact congrArg (Visit.mk (graph Y μ ν E P)) he
    rw [hv] at hd
    exact hd

theorem moved {q : Index n × Index n} (h : K.move = some q) :
    K.continues ∧ E.admitted ν s ∧
    gap E.keep (bits Y q.1) (bits Y q.2) ν.p /
      prob ν.p E.keep < s.p (-32000064) ∧
    ∀ i, K.epoch.keep i ↔ E.keep i ∧ bits Y q.1 i = bits Y q.2 i := by
  cases K with
  | merge ha m hc =>
    cases h
    have hb (k : Index g.size) : bits (Epoch.birth g Y) k = bits Y (g.origin k) :=
      funext (Epoch.birth_bit Y k)
    rw [Epoch.Cheap, Epoch.distance, Epoch.joint, hb, hb] at hc
    refine ⟨trivial, ha, hc, fun i => ?_⟩
    change E.keep i ∧ bits (Epoch.birth g Y) m.edge.1 i =
      bits (Epoch.birth g Y) m.edge.2 i ↔ _
    rw [hb, hb]
  | _ => contradiction

theorem loss (i : ι) (hi : E.keep i) (he : ¬K.epoch.keep i) :
    (∃ q, K.move = some q ∧ FilterEpoch.split (bits Y) q i) ∨
      K.sweep ∧ ¬within (bits Y) s K.store i := by
  cases hm : K.move with
  | some q =>
    exact .inl ⟨q, rfl, fun h => he ((K.moved hm).2.2.2 i |>.mpr ⟨hi,h⟩)⟩
  | none =>
    refine .inr ⟨hm, fun hw => he ?_⟩
    cases K with
    | merge => contradiction
    | update => exact ⟨hi, hw⟩
    | _ => exact hi

end Tick
end
end SFM.FilterSweep.Control
