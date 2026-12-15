module
public import SFM.RelativeGainGuardCommon

/-!
# A guarded experiment starting with a query

Its first action overwrites the initial reply unconditionally. All
supported rows therefore reach the same recorded outcome even if no
common initial sign vector has yet been established.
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
    (q : Q) (k : Kernels.Menu.Signs ↥F → Transfer.Plan Q (Kernels.Menu.Signs ↥F) Z d)
    (r : Kernels.Menu.Signs ↥F) (backup : σ)
    (next : Continue ι Q (Kernels.Menu.Signs ↥F) B Z σ)
    (u : State ι Q σ) (hu : u.positive)

include hu

private theorem sign_path_query (l : List (Letter (Kernels.Menu.Signs ↥F) B)) (hl : l.length = d+2)
    {i : ι} (hi : 0 < ((stage (menu F).Label B y bad (.query q k) r backup next).finish
      ((menu F).exactProblem legal) x u l).weight i) :
    let z := SignOracle.finish (observe F) (x i).val u.paid (.query q k)
    let M := machine B (menu F).Label y bad
    let s := Task.running (.query q k) r
    M.finish s u.paid l =
      (.done z.2 (observe F (x i).val z.1)
        (decide (¬ sign_alarm legal x bad (.query q k) u.paid i)),z.1) ∧
    (M.passes s u.paid l ↔ ¬ sign_alarm legal x bad (.query q k) u.paid i) ∧
    M.calls s u.paid l ≤ d+1 ∧ 0 < u.weight i := by
  simp only [stage, Plan.universal_finish] at hi
  let M := machine B (menu F).Label y bad
  let P := (menu F).exactProblem legal
  change 0 < u.weight i * M.likelihood P x (.running (.query q k) r) u.paid i l at hi
  have h₁ := pos_of_mul_pos_left hi (M.likelihood_nonneg _ _ _ _ _ _)
  have h₂ := pos_of_mul_pos_right hi (hu.1 i)
  cases l with
  | nil => simp at hl
  | cons e l =>
    cases e with
    | inr b =>
      cases b <;> simp [Machine.likelihood,M,machine,Action.prob] at h₂
    | inl r' =>
      have h := path P x B y bad (.query q k) i u.paid (.inl r' :: l) hl.ge h₂
      unfold P at h
      rw [sign_finish] at h
      exact ⟨h.1,h.2.1,h.2.2,h₁⟩

theorem sign_completed_query (l : List (Letter (Kernels.Menu.Signs ↥F) B)) (hl : l.length = d+2)
    {i : ι} (hi : 0 < ((stage (menu F).Label B y bad (.query q k) r backup next).finish
      ((menu F).exactProblem legal) x u l).weight i) :
    let a := stage (menu F).Label B y bad (.query q k) r backup next
    let z := SignOracle.finish (observe F) (x i).val u.paid (.query q k)
    let v := a.finish ((menu F).exactProblem legal) x u l
    0 < u.weight i ∧ v.paid = z.1 ∧
      v.data = next l v.paid v.weight z.2 (observe F (x i).val z.1)
        (decide (¬ sign_alarm legal x bad (.query q k) u.paid i)) ∧
      (a.passes u l ↔ ¬ sign_alarm legal x bad (.query q k) u.paid i) ∧ a.calls u l ≤ d+1 := by
  obtain ⟨hf,hk,hc,h₁⟩ := sign_path_query legal x B y bad q k r backup next u hu l hl hi
  simp only [stage, Plan.universal_finish, Plan.universal_passes, Plan.universal_calls]
  refine ⟨h₁, congrArg Prod.snd hf, ?_, hk, hc⟩
  let a := batch (menu F).Label B y bad (.query q k) r backup next
  let v := a.last ((menu F).exactProblem legal) x u l
  let z := SignOracle.finish (observe F) (x i).val u.paid (.query q k)
  have he : v.data = .done z.2 (observe F (x i).val z.1)
      (decide (¬ sign_alarm legal x bad (.query q k) u.paid i)) := congrArg Prod.fst hf
  change close B backup next l v = next l v.paid v.weight _ _ _
  rw [close, he]

theorem sign_rejection_eq_query :
    rejection ((menu F).exactProblem legal) x
      (stage (menu F).Label B y bad (.query q k) r backup next) u hu =
      prob (u.rows hu).p (sign_alarm legal x bad (.query q k) u.paid) := by
  let a := stage (menu F).Label B y bad (.query q k) r backup next
  let μ := trialLaw ((menu F).exactProblem legal) x a.pilot a.localState u.paid (u.rows hu) a.length
  have hm : Projects (u.rows hu) μ Prod.fst := trial_rows _ _ _ _ _ _ _
  refine Eq.trans ?_ (hm.probability (sign_alarm legal x bad (.query q k) u.paid))
  unfold rejection prob
  refine sum_congr rfl fun w _ => ?_
  change μ.p w * _ = μ.p w * _
  rcases (μ.nonneg w).eq_or_lt with hw | hw
  · rw [← hw, zero_mul, zero_mul]
  have hi : 0 < (a.last ((menu F).exactProblem legal) x u (List.ofFn w.2)).weight w.1 := by
    have hp := (u.support hu _).mp (hm.positive hw)
    have ha := pos_of_mul_pos_right hw ((u.rows hu).nonneg w.1)
    exact mul_pos hp ha
  have hk := (sign_completed_query legal x B y bad q k r backup next u hu (List.ofFn w.2)
    (by rw [List.length_ofFn]; rfl) hi).2.2.2.1
  simp only [flag,hk,not_not]

theorem sign_common_query (l : List (Letter (Kernels.Menu.Signs ↥F) B)) (hl : l.length = d+2)
    (hp : ((stage (menu F).Label B y bad (.query q k) r backup next).finish
      ((menu F).exactProblem legal) x u l).positive) :
    let a := stage (menu F).Label B y bad (.query q k) r backup next
    let v := a.finish ((menu F).exactProblem legal) x u l
    ∃ (z : Z) (r' : Kernels.Menu.Signs ↥F) (b : Bool),
      v.data = next l v.paid v.weight z r' b ∧ (a.passes u l ↔ b = true) ∧
      ∀ i, 0 < v.weight i →
        SignOracle.finish (observe F) (x i).val u.paid (.query q k) = (v.paid,z) ∧
          r' = observe F (x i).val v.paid := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hp.2.ne'
  have hi' := (hp.1 i).lt_of_ne hi.symm
  obtain ⟨_,_,hc,hpass,_⟩ := sign_completed_query legal x B y bad q k r backup next u hu l hl hi'
  refine ⟨_,_,_,hc,?_,fun j hj => ?_⟩
  · exact hpass.trans decide_eq_true_iff.symm
  have hj' := (sign_completed_query legal x B y bad q k r backup next u hu l hl hj).2.1
  have he := (sign_path_query legal x B y bad q k r backup next u hu l hl hi').1.symm.trans
    (sign_path_query legal x B y bad q k r backup next u hu l hl hj).1
  simp only [Prod.mk.injEq, Task.done.injEq] at he
  exact ⟨Prod.ext hj'.symm he.1.1.symm, he.1.2.1.trans (congrArg (observe F (x j).val) hj'.symm)⟩

end RelativeGain.Guard
end
end SFM

