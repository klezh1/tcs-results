module

public import SFM.SlabLocalStored
public import SFM.RelativeGainAlarm
public import SFM.PriorBoardTime

/-!
# Physical birth batch with one terminal virtual check

Both alarms refer to the same deterministic history on the original
oracle. The entire prior probability of their union is bounded before
the launch. The continuation obtains a stored width form per slab
and the measured witness for the tail check.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Kernels Resample FiniteMenu FilterTail RelativeGain InformationCost Prior
open scoped Classical
noncomputable section

abbrev Continue (n : ℕ) (Ω σ B Data : Type) (M : Global n) :=
  List (Letter (Menu.Signs M.I) B) → List (Finset (Fin n)) → (Ω → ℝ) →
    Stored n σ → Menu.Signs M.I → Bool → Data

namespace Setup
variable {n : ℕ} {α ι σ Ω B Data : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [Fintype Ω] [DecidableEq α] [DecidableEq ι]
  {ρ : RestrictionAudit.Labels (Fin n) α} {D : Slab.Layout α ι σ}
  {s : Budget.Scale} {L : Limits s n σ}
  {hm : ∀ z, (D.region z).card ≤ slabSize s} {M : Global n}
  {x : Ω → {f : Finset (Fin n) → ℝ // IsSubmodular f}}
  {u : State Ω (Finset (Fin n)) Data} {hu : u.positive}
  (A : Setup ρ D L hm M (u.rows hu) (fun i => (x i).val))
  [Fintype B] (r : Menu.Signs M.I) (backup : Data) (next : Continue n Ω σ B Data M)

def stage :=
  Guard.stage M.observation.Label B (∅ : Finset (Fin n))
    (bad ρ D L hm M (fun i => (x i).val) A.tapes) A.plan r backup
    (fun l h w U v b => next l h w (A.store U v) v b)

theorem length : (A.stage r backup next).length = A.depth+1 := rfl

theorem time : (A.stage r backup next).length ≤ n^50 := L.duration A.cost

variable (hr : ∀ i, 0 < u.weight i → r = observe M.target (x i).val u.paid)

include hr in
theorem rejection :
    Guard.rejection (M.observation.exactProblem IsSubmodular) x
      (A.stage r backup next) u hu ≤ Control.failure n := by
  exact (Guard.sign_rejection_le_iff IsSubmodular x B ∅
    (bad ρ D L hm M (fun i => (x i).val) A.tapes) A.plan r backup
    (fun l h w U v b => next l h w (A.store U v) v b) u hu hr _).mpr (A.risk _)

include hr in
theorem finish (l : List (Letter (Menu.Signs M.I) B))
    (hl : l.length = (A.stage r backup next).length) {i : Ω}
    (hi : 0 < ((A.stage r backup next).finish
      (M.observation.exactProblem IsSubmodular) x u l).weight i) :
    let a := A.stage r backup next
    let z := SignOracle.finish (observe M.target) (x i).val u.paid A.plan
    let w := a.finish (M.observation.exactProblem IsSubmodular) x u l
    let v := observe M.target (x i).val w.paid
    let R := A.store z.2 v
    0 < u.weight i ∧ w.paid = z.1 ∧
      w.data = next l w.paid w.weight R v (decide (a.passes u l)) ∧
      a.calls u l ≤ A.depth ∧ R.Known M ρ D w.paid ∧
      (a.passes u l → R.Good ρ D s hm (x i).val) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := Guard.sign_completed IsSubmodular x B ∅
    (bad ρ D L hm M (fun j => (x j).val) A.tapes) A.plan r backup
    (fun l h w U v b => next l h w (A.store U v) v b) u hu hr l hl hi
  let z := SignOracle.finish (observe M.target) (x i).val u.paid A.plan
  have hw : ((A.stage r backup next).finish
      (M.observation.exactProblem IsSubmodular) x u l).paid = z.1 := h₁
  refine ⟨h₀,h₁,?_,h₄,?_,?_⟩
  · rw [hw]
    have eb : (A.stage r backup next).passes u l =
        (¬ Guard.sign_alarm IsSubmodular x
          (bad ρ D L hm M (fun j => (x j).val) A.tapes) A.plan u.paid i) := propext h₃
    have hb : decide ((A.stage r backup next).passes u l) =
        decide (¬ Guard.sign_alarm IsSubmodular x
          (bad ρ D L hm M (fun j => (x j).val) A.tapes) A.plan u.paid i) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,eb]
    rw [hb]
    erw [h₁] at h₂
    exact h₂
  · rw [hw]
    exact A.store_known u.paid i _
  · intro hp
    rw [hw]
    exact A.store_good z.1 i _ z.2 (h₃.mp hp)

end Setup
end
end SFM.SlabLocal
