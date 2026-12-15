module

public import SFM.SlabLocalStage
public import SFM.RelativeGainGuardQuery

/-!
# A setup action without a stored initial reply

At an arbitrary controller node, query the empty set first. Subsequent
sign observations then refer to the actual paid history. The terminal
check is the only branch that uses hidden information. On each complete
word the stored answers and the signs are common to its positive rows.
-/

@[expose] public section
namespace SFM.SlabLocal.Setup
open Finset Kernels Resample FiniteMenu FilterTail RelativeGain InformationCost Prior
open scoped Classical
noncomputable section

variable {n : ℕ} {α ι σ Ω B Data : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [Fintype Ω] [DecidableEq α] [DecidableEq ι]
  {ρ : RestrictionAudit.Labels (Fin n) α} {D : Slab.Layout α ι σ}
  {s : Budget.Scale} {L : Limits s n σ}
  {hm : ∀ z, (D.region z).card ≤ slabSize s} {M : Global n}
  {x : Ω → {f : Finset (Fin n) → ℝ // IsSubmodular f}}
  {u : State Ω (Finset (Fin n)) Data} {hu : u.positive}
  (A : Setup ρ D L hm M (u.rows hu) (fun i => (x i).val))
  [Fintype B] (backup : Data) (next : Continue n Ω σ B Data M)

def alarm := bad ρ D L hm M (fun i => (x i).val) A.tapes

def initial :=
  Guard.stage M.observation.Label B (∅ : Finset (Fin n))
    A.alarm (.query ∅ (fun _ => A.plan)) (observe M.target 0 []) backup
    (fun l h w U v b => next l h w (A.store U v) v b)

theorem initial_length : (A.initial backup next).length = A.depth+2 := rfl

theorem initial_risk :
    Guard.rejection (M.observation.exactProblem IsSubmodular) x
      (A.initial backup next) u hu ≤ Control.failure n := by
  exact (Guard.sign_rejection_eq_query IsSubmodular x B ∅ A.alarm ∅
    (fun _ => A.plan) (observe M.target 0 []) backup
    (fun l h w U v b => next l h w (A.store U v) v b) u hu).trans_le (A.risk (∅ :: u.paid))

variable (l : List (Letter (Menu.Signs M.I) B))
  (hl : l.length = (A.initial backup next).length)
  (hp : ((A.initial backup next).finish (M.observation.exactProblem IsSubmodular) x u l).positive)

include hl hp in
theorem initial_output :
    let a := A.initial backup next
    let w := a.finish (M.observation.exactProblem IsSubmodular) x u l
    ∃ (R : Stored n σ) (v : Menu.Signs M.I) (b : Bool),
      w.data = next l w.paid w.weight R v b ∧
      (a.passes u l ↔ b = true) ∧ a.calls u l ≤ A.depth + 1 ∧
      R.Known M ρ D w.paid ∧
      ∀ i, 0 < w.weight i →
        0 < u.weight i ∧ v = observe M.target (x i).val w.paid ∧
        (b = true → R.Good ρ D s hm (x i).val) := by
  let a := A.initial backup next
  let w := a.finish (M.observation.exactProblem IsSubmodular) x u l
  obtain ⟨U,v,b,he,hb,hall⟩ := Guard.sign_common_query IsSubmodular x B ∅ A.alarm ∅
    (fun _ => A.plan) (observe M.target 0 []) backup
    (fun l h w U v b => next l h w (A.store U v) v b) u hu l hl hp
  have path (i : Ω) (hi : 0 < w.weight i) :=
    Guard.sign_completed_query IsSubmodular x B ∅ A.alarm ∅ (fun _ => A.plan)
      (observe M.target 0 []) backup (fun l h w U v b => next l h w (A.store U v) v b)
      u hu l hl hi
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hp.2.ne'
  have hi' := (hp.1 i).lt_of_ne hi.symm
  refine ⟨A.store U v,v,b,he,hb,(path i hi').2.2.2.2,?_,?_⟩
  · have hz : SignOracle.finish (observe M.target) (x i).val (∅ :: u.paid) A.plan =
        (w.paid,U) := (hall i hi').1
    have hh := A.store_known (∅ :: u.paid) i v
    dsimp only at hh
    rw [hz] at hh
    exact hh
  · intro j hj
    obtain ⟨hz,hv⟩ := hall j hj
    refine ⟨(path j hj).1,hv,fun h => ?_⟩
    have ok := (path j hj).2.2.2.1.mp (hb.mpr h)
    unfold Guard.sign_alarm at ok
    rw [hz] at ok
    dsimp only at ok
    rw [← hv] at ok
    exact A.store_good w.paid j v U ok

end
end SFM.SlabLocal.Setup
