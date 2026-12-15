module

public import SFM.CenterUpdateHistory
public import SFM.CenterUpdateThresholds
public import SFM.CenterUpdateStored
public import SFM.PriorFile
public import SFM.InformationCostBoardSteady
public import SFM.RestrictionAuditResponse

/-!
# The projected center at a live work file

The checks in this file belong to the ordinary work controller. They
precede the mark test and all current measurements. The restriction
invariants are required only on positive rows. On the normalized
retained support both the permanent and the temporary naming maps
recover the designated minimizer.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget RestrictionAudit
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {g : Ground n} {s : Scale}
    {G : Grid s n} {C : Ground n → Type}

structure Center (π : Input n ι) (u : Desk T G ι C) (hu : u.positive) (b : ℕ)
    (E : Epoch g ι) (f : File s G ι C g) : Prop where
  stage : u.data.stage = .work g b E f
  legal : Legal s π u
  ready : f.registers.Ready (target π) b u.data.past.time
  live : ((f.registers.visit u.data.past.time (u.rows hu) E).stack (target π) b).Live
    u.data.past.time
  admitted : E.admitted (u.rows hu) s
  drift : Program.Drift s π (File.view G ι C) u hu f
  stable : E.Stable (target π) (u.rows hu) s

namespace Center
variable {π : Input n ι} {u : Desk T G ι C} {hu : u.positive} {b : ℕ}
    {E : Epoch g ι} {f : File s G ι C g}
    (P : Center π u hu b E f)

include P
theorem valid : E.Valid (target π) (u.rows hu).p :=
  Epoch.Valid.restrict E (target π) (P.legal.work _ _ _ _ P.stage).2.2 (fun i => (u.support hu i).mp)

theorem checked : (f.registers.visit u.data.past.time (u.rows hu) E).Good (target π) b := by
  refine ⟨P.ready.opened, f.registers.frozen.checked_live (target π) b
    u.data.past.time (u.rows hu) E P.ready.valid P.live P.admitted ?_ P.valid P.stable⟩
  intro i j
  by_cases h : i = j
  · subst j
    simp [distance,Movement.prob,Movement.flag]
  · exact P.drift i j h

def anchor := f.registers.anchor (target π) b u.data.past.time (u.rows hu) E P.checked P.ready

theorem projection : Projection P.anchor.screen E.live := P.anchor.project P.valid P.stable

def birth := f.registers.frozen.epoch (target π) b P.ready.opened

theorem standard : P.birth.Standard := ⟨rfl,rfl⟩

def order : Fin E.live.size ↪ ℕ :=
  (Projection.source E.live).trans P.standard.embedding

def law := supported (u.rows hu) E.keep (E.retained_pos (u.rows hu) s P.admitted)

theorem kept (i : ι) : i ∈ P.law.support ↔ E.keep i ∧ 0 < u.weight i := by
  rw [law,mem_supported,u.support]

theorem retains (i : ι) (hi : i ∈ P.law.support) :
    Retains E.restriction.labels (designated (π.sample i).val) := by
  have hh := (P.kept i).mp hi
  have hv := (P.legal.work _ _ _ _ P.stage).2
  exact Epoch.Valid.retains E (target π) hv.2 hv.1 i hh.2 hh.1

variable (M : FiniteMenu.Global n)

theorem reply
    (h : Uniform ((FiniteMenu.menu M.target).exactProblem IsSubmodular) π.sample u) :
    Nonempty (LiveProgress.Reply P.law (fun i => (π.sample i).val) M.target u.paid) :=
  ready_reply M.target π.sample u hu h E.keep (E.retained_pos _ s P.admitted)

theorem price_cells :
    (f.registers.after (target π) b u.data.past.time (u.rows hu) E True).watch =
      some P.anchor.old := by
  rw [Registers.after_mark _ _ _ _ _ _ trivial P.checked]
  exact P.anchor.chosen

end Center
end
end SFM.Prior.Control
