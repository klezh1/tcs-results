module
public import SFM.RelativeGainReplay
public import SFM.RelativeGainPlan

/-!
# One pilot state type for the entire finite-prior menu

A pilot can always replay its current state from the word consumed
since its launch. Consequently unrelated internal data types do not
force different types of experiments or controllers. No finite bound
on the number of possible internal states is used.
-/

@[expose] public section
namespace SFM.InformationCost.Plan
open Finset Prior Resample Movement
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ ϕ D : Type} {S : List Q → Type}
    [Fintype B] (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)
    (p : Plan ι Q R Y B σ τ S)

/-- A state embedding with a left inverse gives an alternative encoding.
For example, either side of a tagged sum can encode a pilot. -/
def lift_state (enc : τ → ϕ) (dec : ϕ → τ) (he : Function.LeftInverse dec enc) :
    p.Replay ϕ where
  start := enc p.localState
  decode := dec
  next a e := enc (p.pilot.update (dec a) e)
  initial := he _
  step _ _ := he _

def byWord : p.Replay (List (Letter R B)) where
  start := []
  decode l := l.foldl p.pilot.update p.localState
  next l e := l ++ [e]
  initial := rfl
  step := by intro l e; rw [List.foldl_append]; rfl

def universal : Plan ι Q R Y B σ (List (Letter R B)) S := p.byWord.plan

@[simp] theorem universal_length : p.universal.length = p.length := rfl

theorem universal_action (l : List (Letter R B)) (h : List Q) :
    p.universal.pilot.act l h = p.pilot.act (l.foldl p.pilot.update p.localState) h := rfl

theorem universal_first (s : State ι Q D) : p.universal.first s = p.first s := rfl

@[simp] theorem universal_calls (z : State ι Q D) (l : List (Letter R B)) :
    p.universal.calls z l = p.calls z l :=
  p.byWord.calls z l

@[simp] theorem universal_passes (z : State ι Q D) (l : List (Letter R B)) :
    p.universal.passes z l ↔ p.passes z l :=
  p.byWord.passes z l

@[simp] theorem universal_finish (z : State ι Q D) (l : List (Letter R B)) :
    p.universal.finish P x z l = p.finish P x z l :=
  p.byWord.finish P x z l

@[simp] theorem universal_likelihood (h : List Q) (i : ι) (l : List (Letter R B)) :
    p.universal.pilot.likelihood P x p.universal.localState h i l =
      p.pilot.likelihood P x p.localState h i l :=
  p.byWord.likelihood P x h i l

variable [Fintype R]

theorem universal_wordLaw (h : List Q) (i : ι) :
    p.universal.wordLaw P x h i = p.wordLaw P x h i := by
  unfold wordLaw
  congr 1
  funext w
  exact p.universal_likelihood P x h i (List.ofFn w)

variable [Fintype ι]

theorem universal_trial (h : List Q) (μ : Law ι) :
    trialLaw P x p.universal.pilot p.universal.localState h μ p.universal.length =
      trialLaw P x p.pilot p.localState h μ p.length :=
  p.byWord.trial P x h μ

@[simp] theorem universal_gain {L U : Type*} {Z : U → Type*} [Fintype L] [Fintype U]
    [∀ j, Fintype (Z j)] (h : List Q) (μ : Law ι) (X : L → ι → Bool)
    (W : Records ι U Z) (b n : ℝ) :
    p.universal.gain P x h μ X W b n = p.gain P x h μ X W b n :=
  p.byWord.gain P x h μ X W b n

theorem universal_tests {L U E : Type*} {Z : U → Type*} [Fintype L] [Fintype U]
    [∀ j, Fintype (Z j)] (f : E → Plan ι Q R Y B σ τ S) (cost : E → ℕ)
    (h : List Q) (μ : Law ι) (X : L → ι → Bool) (W : Records ι U Z) (b n : ℝ) :
    tests P x (fun e => (f e).universal) cost h μ X W b n =
      tests P x f cost h μ X W b n := by
  simp only [tests, universal_gain]

end
end SFM.InformationCost.Plan
