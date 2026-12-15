module
public import SFM.RelativeGainAlarm

/-!
# Public terminal output for a guarded plan

All rows still possible after a single transcript have the same terminal
signs, output and rejection bit, regardless of what the host stores.
-/

@[expose] public section
namespace SFM
open Finset Prior InformationCost Movement RelativeGain
open scoped Classical
noncomputable section

namespace RelativeGain.Guard
open FiniteMenu

variable {Q Z ι σ : Type} [Fintype Q] [Fintype ι]
    {F : Finset (Kernels.Form Q)} (legal : (Q → ℝ) → Prop)
    (x : ι → {f // legal f}) (B : Type) [Fintype B] (y : Q)
    (bad : Alarm ι Q (Kernels.Menu.Signs ↥F) Z) {d : ℕ}
    (p : Transfer.Plan Q (Kernels.Menu.Signs ↥F) Z d)
    (r : Kernels.Menu.Signs ↥F) (backup : σ)
    (next : Continue ι Q (Kernels.Menu.Signs ↥F) B Z σ)
    (u : State ι Q σ) (hu : u.positive)
    (hr : ∀ i, 0 < u.weight i → r = observe F (x i).val u.paid)

include hu hr

private theorem sign_end (l : List (Letter (Kernels.Menu.Signs ↥F) B)) (hl : l.length = d+1)
    {i : ι} (hi : 0 < ((stage (menu F).Label B y bad p r backup next).finish
      ((menu F).exactProblem legal) x u l).weight i) :
    let z := SignOracle.finish (observe F) (x i).val u.paid p
    (machine B (menu F).Label y bad).finish (.running p r) u.paid l =
      (.done z.2 (observe F (x i).val z.1) (decide (¬ sign_alarm legal x bad p u.paid i)),z.1) := by
  simp only [stage, Plan.universal_finish] at hi
  let M := machine B (menu F).Label y bad
  change 0 < u.weight i * M.likelihood ((menu F).exactProblem legal) x
    (.running p r) u.paid i l at hi
  have h₁ := pos_of_mul_pos_left hi (M.likelihood_nonneg _ _ _ _ _ _)
  have h₂ := pos_of_mul_pos_right hi (hu.1 i)
  rw [hr i h₁] at h₂ ⊢
  have h := (path ((menu F).exactProblem legal) x B y bad p i u.paid l hl.ge h₂).1
  rw [sign_finish] at h
  exact h

theorem sign_common (l : List (Letter (Kernels.Menu.Signs ↥F) B)) (hl : l.length = d+1)
    (hp : ((stage (menu F).Label B y bad p r backup next).finish
      ((menu F).exactProblem legal) x u l).positive) :
    let a := stage (menu F).Label B y bad p r backup next
    let v := a.finish ((menu F).exactProblem legal) x u l
    ∃ (z : Z) (r' : Kernels.Menu.Signs ↥F) (b : Bool),
      v.data = next l v.paid v.weight z r' b ∧ (a.passes u l ↔ b = true) ∧
      ∀ i, 0 < v.weight i →
        SignOracle.finish (observe F) (x i).val u.paid p = (v.paid,z) ∧
          r' = observe F (x i).val v.paid := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hp.2.ne'
  have hi' := (hp.1 i).lt_of_ne hi.symm
  obtain ⟨_,_,hc,hpass,_⟩ := sign_completed legal x B y bad p r backup next u hu hr l hl hi'
  refine ⟨_,_,_,hc,?_,fun j hj => ?_⟩
  · exact hpass.trans decide_eq_true_iff.symm
  have hj' := (sign_completed legal x B y bad p r backup next u hu hr l hl hj).2.1
  have he := (sign_end legal x B y bad p r backup next u hu hr l hl hi').symm.trans
    (sign_end legal x B y bad p r backup next u hu hr l hl hj)
  simp only [Prod.mk.injEq, Task.done.injEq] at he
  exact ⟨Prod.ext hj'.symm he.1.1.symm, he.1.2.1.trans (congrArg (observe F (x j).val) hj'.symm)⟩

end RelativeGain.Guard
end
end SFM
