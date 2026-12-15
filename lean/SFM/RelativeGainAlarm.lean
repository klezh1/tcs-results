module
public import SFM.RelativeGainGuard
public import SFM.PriorBoard
public import SFM.FiniteMenu

/-!
# Terminal checks on the actual sign oracle

For the exact observation problem, rejection has precisely the prior
probability of the specified alarm on the deterministic final masks
and signs. The alarm used in the host union bound may therefore be
written either on the original rows or on rejected words.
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

omit [Fintype ι] in
theorem sign_finish (i : ι) (h : List Q) :
    SignOracle.finish (PolicyTrace.reply ((menu F).exactProblem legal)) (x i) h p =
      SignOracle.finish (observe F) (x i).val h p := by
  induction p generalizing h with
  | output => rfl
  | query q k ih => exact ih _ _

def sign_alarm (h : List Q) (i : ι) : Prop :=
  let z := SignOracle.finish (observe F) (x i).val h p
  bad i z.1 (observe F (x i).val z.1) z.2

omit [Fintype ι] in
theorem alarm_eq (h : List Q) :
    alarm ((menu F).exactProblem legal) x bad p h = sign_alarm legal x bad p h := by
  funext i
  rw [alarm, sign_alarm, sign_finish]
  rfl

include hr hu

theorem sign_rejection_eq :
    rejection ((menu F).exactProblem legal) x (stage (menu F).Label B y bad p r backup next) u hu =
      prob (u.rows hu).p (sign_alarm legal x bad p u.paid) := by
  rw [rejection_eq ((menu F).exactProblem legal) x B y bad p r backup next u hu hr, alarm_eq]

theorem sign_rejection_le_iff (δ : ℝ) :
    rejection ((menu F).exactProblem legal) x (stage (menu F).Label B y bad p r backup next) u hu ≤ δ ↔
      prob (u.rows hu).p (fun i =>
        let z := SignOracle.finish (observe F) (x i).val u.paid p
        bad i z.1 (observe F (x i).val z.1) z.2) ≤ δ := by
  rw [sign_rejection_eq legal x B y bad p r backup next u hu hr]
  rfl

theorem sign_completed (l : List (Letter (Kernels.Menu.Signs ↥F) B)) (hl : l.length = d+1)
    {i : ι} (hi : 0 < ((stage (menu F).Label B y bad p r backup next).finish
      ((menu F).exactProblem legal) x u l).weight i) :
    let a := stage (menu F).Label B y bad p r backup next
    let z := SignOracle.finish (observe F) (x i).val u.paid p
    let v := a.finish ((menu F).exactProblem legal) x u l
    0 < u.weight i ∧ v.paid = z.1 ∧
      v.data = next l v.paid v.weight z.2 (observe F (x i).val z.1)
        (decide (¬ sign_alarm legal x bad p u.paid i)) ∧
      (a.passes u l ↔ ¬ sign_alarm legal x bad p u.paid i) ∧ a.calls u l ≤ d := by
  have h := completed ((menu F).exactProblem legal) x B y bad p r backup next u hu hr l hl hi
  rw [sign_finish, alarm_eq] at h
  exact h

end RelativeGain.Guard

namespace InformationCost.Macro

variable {Ω Code Q A R Y ι B σ τ : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] [Fintype R]
    (P : Kernels.Problem Ω Code Q A R Y S) (M : Macro ι Q R Y B σ τ S)
    (π : Kernels.Law Ω ι) (u : State ι Q σ) (hu : u.positive)

theorem report_rejection :
    M.report P π u hu (fun _ => flag (fun l => ¬ (M.offer u hu).passes u l)) =
      Guard.rejection P π.sample (M.offer u hu) u hu := rfl

theorem report_prior (E : ι → Prop) :
    M.report P π u hu (fun i _ => flag E i) = prob (u.rows hu).p E :=
  (trial_rows P π.sample (M.offer u hu).pilot (M.offer u hu).localState
    u.paid (u.rows hu) (M.offer u hu).length).probability E

end InformationCost.Macro
end
end SFM
