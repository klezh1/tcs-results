module
public import SFM.InformationCostPlan

/-!
# Re-encoding the state of a plan

A decoder that commutes with the one-letter update suffices to reproduce
the original machine. All comparisons here hold word by word, even for
words having probability zero. The boundary state and continuation are
unchanged.
-/

@[expose] public section
namespace SFM.InformationCost.Plan
open Finset Prior Resample
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ ϕ D : Type} {S : List Q → Type}
    [Fintype B] (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)
    (p : Plan ι Q R Y B σ τ S)

/-- Only states that encode the current pilot, with no change in the
observable action, are used by the replacement. -/
structure Replay (p : Plan ι Q R Y B σ τ S) (ϕ : Type) where
  start : ϕ
  decode : ϕ → τ
  next : ϕ → Letter R B → ϕ
  initial : decode start = p.localState
  step : ∀ a e, decode (next a e) = p.pilot.update (decode a) e

namespace Replay
variable {p} (C : p.Replay ϕ)

def machine : Machine ι Q R Y B ϕ S where
  act a := p.pilot.act (C.decode a)
  update := C.next
  answer a := p.pilot.answer (C.decode a)

def plan : Plan ι Q R Y B σ ϕ S where
  remaining := p.remaining
  pilot := C.machine
  localState := C.start
  close l z := p.close l (repack z (C.decode z.data))

theorem finish_machine (a : ϕ) (h : List Q) (l : List (Letter R B)) :
    (C.decode (C.machine.finish a h l).1, (C.machine.finish a h l).2) =
    p.pilot.finish (C.decode a) h l := by
  induction l generalizing a h with
  | nil => rfl
  | cons e l ih =>
    rw [Machine.finish, Machine.finish, ih]
    simp only [machine, C.step]

theorem calls_machine (a : ϕ) (h : List Q) (l : List (Letter R B)) :
    C.machine.calls a h l = p.pilot.calls (C.decode a) h l := by
  induction l generalizing a h with
  | nil => rfl
  | cons e l ih =>
    rw [Machine.calls, Machine.calls, ih]
    simp only [machine, C.step]

theorem passes_machine (a : ϕ) (h : List Q) (l : List (Letter R B)) :
    C.machine.passes a h l ↔ p.pilot.passes (C.decode a) h l := by
  induction l generalizing a h with
  | nil => exact Iff.rfl
  | cons e l ih =>
    rw [Machine.passes, Machine.passes, ih]
    simp only [machine, C.step]

theorem likelihood_machine (a : ϕ) (h : List Q) (i : ι) (l : List (Letter R B)) :
    C.machine.likelihood P x a h i l = p.pilot.likelihood P x (C.decode a) h i l := by
  induction l generalizing a h with
  | nil => rfl
  | cons e l ih =>
    rw [Machine.likelihood, Machine.likelihood, ih]
    simp only [machine, C.step]

theorem length : C.plan.length = p.length := rfl

theorem calls (z : State ι Q D) (l : List (Letter R B)) :
    C.plan.calls z l = p.calls z l := by
  change C.machine.calls C.start z.paid l = _
  rw [C.calls_machine, C.initial]
  rfl

theorem passes (z : State ι Q D) (l : List (Letter R B)) :
    C.plan.passes z l ↔ p.passes z l := by
  change C.machine.passes C.start z.paid l ↔ _
  rw [C.passes_machine, C.initial]
  exact Iff.rfl

theorem likelihood (h : List Q) (i : ι) (l : List (Letter R B)) :
    C.plan.pilot.likelihood P x C.plan.localState h i l =
      p.pilot.likelihood P x p.localState h i l := by
  change C.machine.likelihood P x C.start h i l = _
  rw [C.likelihood_machine, C.initial]

theorem last (z : State ι Q D) (l : List (Letter R B)) :
    repack (C.plan.last P x z l) (C.decode (C.plan.last P x z l).data) =
      p.last P x z l := by
  have he := C.finish_machine C.start z.paid l
  rw [C.initial] at he
  simp only [Plan.last, repack, C.likelihood]
  congr 1
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

theorem finish (z : State ι Q D) (l : List (Letter R B)) :
    C.plan.finish P x z l = p.finish P x z l := by
  rw [Plan.finish, Plan.finish, ← C.last P x z l]
  rfl

variable [Fintype ι] [Fintype R]

theorem trial (h : List Q) (μ : Law ι) :
    trialLaw P x C.plan.pilot C.plan.localState h μ C.plan.length =
      trialLaw P x p.pilot p.localState h μ p.length := by
  unfold trialLaw
  congr 1
  funext a
  rw [C.likelihood]
  rfl

open Movement
theorem gain {L U : Type*} {Z : U → Type*} [Fintype L] [Fintype U]
    [∀ j, Fintype (Z j)] (h : List Q) (μ : Law ι) (X : L → ι → Bool)
    (W : Records ι U Z) (b n : ℝ) :
    C.plan.gain P x h μ X W b n = p.gain P x h μ X W b n := by
  rw [Plan.gain, Plan.gain, C.trial]
  rfl

end Replay
end
end SFM.InformationCost.Plan
