module
public import SFM.RelativeGainUniversal
public import SFM.RelativeGainExecution

/-!
# A universal plan for a physically measured experiment

Any finite policy can be committed as one batch. One additional position
permits even a zero-cost immediate answer. At an actual completion the
outer controller receives the final list of paid addresses, row weights
and the complete physical trace. Its data type is independent of the
policy's internal answer type.
-/

@[expose] public section
namespace SFM.RelativeGain.Physical
open Finset Resample Movement InformationCost Prior MeasuredSample MeasuredSample.Run
open PolicyTrace
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y Z ι B σ D : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] (P : Kernels.Problem Ω Code Q A R Y S)
    (x : ι → Ω) {h : List Q} {q b : ℕ} (p : Kernels.Policy Q R Z S h q b)
    (w : ι → ℝ) (y : Y)

abbrev Continue (ι Q R B Z σ : Type) (S : List Q → Type) :=
  List (Letter R B) → List Q → (ι → ℝ) → Option (Trace Q R Z S) → σ

variable (next : Continue ι Q R B Z σ S)

def endData (l : List (Letter R B)) (u : State ι Q (State ι Q (ℕ × Frame Q R Z S))) : σ :=
  next l u.paid u.weight (project none some u.data.data.2)

def stage : Plan ι Q R Y B σ (List (Letter R B)) S :=
  (pilot P x p (rule (fun _ => y)) Prod.mk w (q+b) (endData next)).universal

@[simp] theorem stage_length : (stage P x p w y next).length = q+b+1 := rfl

/-- Project the public word onto any single field, including the output. -/
def report (fallback : D) (g : Trace Q R Z S → D) : Word R B (q+b+1) → D :=
  read P x p (rule (fun _ => y)) Prod.mk w (q+b) (fun a => project fallback g a.2)

variable [Fintype R] (hw : ∀ i, 0 ≤ w i)

include hw

theorem stage_payoff (valid : Code → Z → Prop) {i : ι} (hi : 0 < w i)
    (fallback : D) (g : Trace Q R Z S → D) (f : D → ℝ) :
    avg ((stage P x p w y next).wordLaw P x h i)
      (fun v => f (report P x p w y fallback g v)) =
    (trial (withAnswer P valid) (x i) p).mean (fun z => f (g z)) := by
  unfold stage
  rw [Plan.universal_wordLaw]
  exact payoff P x p w (q+b) (endData next) (rule_executes (fun _ => y))
    valid ((steps_le p).trans (Nat.le_succ _)) hw hi
    (fun a => project fallback g a.2) g (fun _ _ => rfl) f

theorem stage_bound (a : σ) (l : List (Letter R B)) (hl : l.length = q+b+1)
    (hp : ((stage P x p w y next).finish P x (State.mk a h w) l).positive) :
    let z := stage P x p w y next
    let s := State.mk a h w
    z.calls s l ≤ q ∧ z.passes s l ∧ (z.finish P x s l).paid.length ≤ h.length + q := by
  simp only [stage, Plan.universal_finish, Plan.universal_calls, Plan.universal_passes] at hp ⊢
  exact completion P x p w (q+b) (endData next) (rule_executes (fun _ => y))
    ((steps_le p).trans (Nat.le_succ _)) hw a l hl hp

theorem stage_path (a : σ) (l : List (Letter R B)) (hl : l.length = q+b+1)
    (valid : Code → Z → Prop) {i : ι}
    (hi : 0 < ((stage P x p w y next).finish P x (State.mk a h w) l).weight i) :
    let t := stage P x p w y next
    let s := State.mk a h w
    let r := t.finish P x s l
    let T := withAnswer P valid
    0 < w i ∧ ∃ u : Bits b, 0 < weight T (x i) p u ∧
      let z := execute T (x i) p u
      word (q+b+1) z.log = l ∧ r.paid = addresses h z.log ∧
      r.data = next l r.paid r.weight (some z) ∧
      t.calls s l = calls z.log ∧ t.passes s l := by
  simp only [stage, Plan.universal_finish, Plan.universal_calls, Plan.universal_passes] at hi ⊢
  obtain ⟨hwi, u, hu, he, hz, hp, hc, ht⟩ := finished P x p w (q+b) (endData next)
    (rule_executes (fun _ => y)) ((steps_le p).trans (Nat.le_succ _)) hw a l hl valid hi
  refine ⟨hwi, u, hu, he, hp, ?_, hc, ht⟩
  let t := pilot P x p (rule (fun _ => y)) Prod.mk w (q+b) (endData next)
  let r := t.last P x (State.mk a h w) l
  change next l r.paid r.weight (project none some r.data.data.2) = _
  change r.data.data = _ at hz
  rw [hz]
  rfl

end
end SFM.RelativeGain.Physical
