module
public import SFM.RelativeGainCharged
public import SFM.RestrictionAuditResponse

/-!
# Information that persists over arbitrary observation batches

Every positive final row was positive initially. Old paid addresses
remain available, and an initially common reply stays common because
each new paid address is followed by its public reply.
-/

@[expose] public section
namespace SFM
open Finset Prior InformationCost RestrictionAudit
open scoped Classical
noncomputable section

namespace InformationCost.Plan

variable {Ω Code Q A R Y ι B σ τ α : Type} {S : List Q → Type}
    [Fintype B] (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)
    (p : Plan ι Q R Y B σ τ S) (u : State ι Q α) (l : List (Letter R B))

theorem paid_suffix : u.paid <:+ (p.finish P x u l).paid := by
  induction l generalizing α p with
  | nil => exact ⟨[],rfl⟩
  | cons e l ih =>
    rw [finish_cons]
    refine List.IsSuffix.trans ?_ (ih (p.tail e) (p.after P x u e))
    change u.paid <:+ (p.first u).paid
    cases p.first u with
    | ask q => exact ⟨[q],rfl⟩
    | _ => exact ⟨[],rfl⟩

theorem uniform (h : Uniform P x u) : Uniform P x (p.finish P x u l) := by
  induction l generalizing α p with
  | nil =>
    obtain ⟨r,hr⟩ := h
    refine ⟨r,fun i hi => hr i ?_⟩
    simpa only [finish,repack,last,Machine.likelihood,mul_one] using hi
  | cons e l ih =>
    rw [finish_cons]
    apply ih
    exact uniform_next P x h ⟨p.first u,fun _ => u.data⟩ e

end InformationCost.Plan

namespace Prior.Control.Proposal

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype B]
    {H : Ground n → Type} {M : Kernels.Menu (SetAt n) I J}
    (q : Proposal T ι B H M) (π : Input n ι) (u : Node T ι H) (l : Tape I B)

theorem paid_suffix : u.paid <:+ (q.finish π u l).paid :=
  (q.main π u).paid_suffix _ _ _ _

theorem paid_subset : u.paid ⊆ (q.finish π u l).paid :=
  (paid_suffix q π u l).subset

theorem uniform (h : Uniform (M.exactProblem IsSubmodular) π.sample u) :
    Uniform (M.exactProblem IsSubmodular) π.sample (q.finish π u l) :=
  (q.main π u).uniform _ _ _ _ h

theorem row_support (hu : u.positive) (hv : (q.finish π u l).positive) (i : ι)
    (hi : 0 < ((q.finish π u l).rows hv).p i) : 0 < (u.rows hu).p i :=
  (u.support hu i).mpr (q.prior_row π u l i (((q.finish π u l).support hv i).mp hi))

theorem later (h : q.supports π u l) :
    u.data.past.time < (q.finish π u l).data.past.time := by
  rw [time,h.1,Plan.length]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

end Prior.Control.Proposal
end
end SFM
