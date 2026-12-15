module

public import SFM.LiveProgressObservation
public import SFM.RestrictionAuditIncumbent

/-!
# A live decision at a paid history of the original oracle

Different inputs can have different true minimizers. Each retained
minimizer must still expand from the current restriction. Only the common
reply is used to choose the incumbent. Its membership in the history
and its optimality in the zero-scale case are proved on original sets.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab SlabSlack Kernels FiniteMenu RestrictionAudit Interleave
open scoped Classical
noncomputable section

variable {γ α ι σ : Type} {β Ω E : Type*}
  [Fintype γ] [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq γ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β]

structure Site (ν : Law Ω) (f : Ω → Finset γ → ℝ) (K : Finset (Form (Finset γ)))
    (l : List (Finset γ)) (ρ : Labels γ α) (D : Layout α ι σ) where
  reply : Reply ν f K l
  comparisons : differences (Finset γ) ⊆ K
  legal : ∀ o ∈ ν.support, IsSubmodular (f o)
  X : Ω → Finset α
  minimum : ∀ o ∈ ν.support, IsMinimizer (f o) (expand ρ (X o))
  paid : ∀ U ∈ needed D ρ, U ∈ l
  L : Ω → σ → ℝ
  widths : ∀ o ∈ ν.support, ∀ z S T, Cut D.A (D.atoms z) S T →
    mass (f o) (expand ρ (D.start z)) (active ρ S) (active ρ T) ≤ L o z

namespace Site
variable {ν : Law Ω} {f : Ω → Finset γ → ℝ} {K : Finset (Form (Finset γ))}
  {l : List (Finset γ)} {ρ : Labels γ α} {D : Layout α ι σ}
  (H : Site ν f K l ρ D) (r : α ↪ β)

def incumbent : Finset γ := choosePaid H.comparisons H.reply.signs ∅ l

theorem readings (o : Ω) (ho : o ∈ ν.support) :
    Readings D ρ (f o) (H.X o) H.incumbent (H.L o) l :=
  readings_of_reply H.comparisons H.reply.signs (H.reply.same o ho)
    (H.legal o ho) (H.minimum o ho) H.paid (H.widths o ho)

theorem support (ν : Law Ω) : ν.support.Nonempty := by
  by_contra hn
  have he := ν.mass
  rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at he
  exact zero_ne_one he

theorem known : H.incumbent ∈ l := by
  obtain ⟨o, ho⟩ := support ν
  exact (H.readings o ho).known

/-- The dummy extension on zero-weight inputs allows ordinary experiments
to keep their original sample space. It is never used in a retained mean. -/
def visit (o : Ω) : Visit D r :=
  if ho : o ∈ ν.support then (H.readings o ho).visit r
  else (H.readings (support ν).choose (support ν).choose_spec).visit r

theorem visit_at (o : Ω) (ho : o ∈ ν.support) :
    H.visit r o = (H.readings o ho).visit r := dite_eq_left ho

def low (o : Ω) : Finset σ :=
  univ.filter fun z =>
    ∃ U ⊆ D.region z, f o (expand ρ (D.start z ∪ U)) < f o H.incumbent

theorem low_eq (o : Ω) (ho : o ∈ ν.support) : (H.visit r o).low = H.low o := by
  rw [H.visit_at r o ho]
  ext z
  rw [low, mem_filter, and_iff_right (mem_univ _)]
  exact (H.readings o ho).low_iff r z

structure Measurements (t : Scale ι) where
  B : Ω → ℝ
  M : Ω → ℝ
  N : ℕ
  nonneg : ∀ o ∈ ν.support, 0 ≤ B o
  calibrated : ∀ o ∈ ν.support,
    Transport.W t.cost (balanced (H.visit r o).g) ≤ M o
  retained : ∀ o ∈ ν.support, ∀ z ∈ H.low o, ∀ x ∈ D.region z,
    Posterior.bit (H.X o) x = Posterior.bit (H.X o) (D.rep x)
  tail : ∀ o ∈ ν.support, (H.low o).card ≤ N

namespace Measurements
variable {H r} {t : Scale ι} (R : H.Measurements r t)

def frame : Frame D r t Ω where
  ν := ν
  V := H.visit r
  B := R.B
  M := R.M
  N := R.N
  nonneg := R.nonneg
  calibrated := R.calibrated
  retained := by
    intro o ho z hz
    rw [H.low_eq r o ho] at hz
    rw [H.visit_at r o ho]
    exact R.retained o ho z hz
  tail := by
    intro o ho
    rw [H.low_eq r o ho]
    exact R.tail o ho

theorem decision {s : Budget.Scale} {T : Tests E}
    (hp : Reply.Paid (ν := ν) (f := f) (l := l) K R.frame.θ)
    (ha : T.admissible s) (P : ∀ h : R.frame.Positive, R.frame.Data s T h) :
    (H.incumbent ∈ l ∧ ∀ o ∈ ν.support, IsMinimizer (f o) H.incumbent) ∨
      ∃ e, 1 ≤ T.allowance e ∧ (T.allowance e : ℝ) ≤ s.n ^ 2 ∧ T.profitable s e := by
  apply Or.imp_left (fun h => And.intro H.known h)
  refine R.frame.decision (Frame.common_sign H.reply hp) ha P H.incumbent f
    (fun o => f o (expand ρ ∅)) (fun o => expand ρ (H.X o)) H.minimum ?_ ?_
  · intro o ho
    change (H.visit r o).f (H.visit r o).X = _
    rw [H.visit_at r o ho]
    rfl
  · intro o ho
    change (H.visit r o).U = _
    rw [H.visit_at r o ho]
    rfl

end Measurements
end Site
end
end SFM.LiveProgress
