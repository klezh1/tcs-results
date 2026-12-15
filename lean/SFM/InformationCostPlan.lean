module

public import SFM.InformationCostMacro
public import SFM.InformationCostProjection
public import SFM.LiveProgressTests

/-!
# Local, prospective costs and gains of a plan

The input to the menu is the posterior, current addresses, labels and
frozen record words. Neither the host rule nor its future behavior is
an argument to the gain computation.
-/

@[expose] public section
namespace SFM.InformationCost.Plan
open Finset Prior Resample Movement RelativeGain Information
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ α : Type} {S : List Q → Type}
    [Fintype B] (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)
    (p : Plan ι Q R Y B σ τ S)

def last (s : State ι Q α) (l : List (Letter R B)) : State ι Q τ :=
  let w := p.pilot.finish p.localState s.paid l
  ⟨w.1, w.2, fun i => s.weight i * p.pilot.likelihood P x p.localState s.paid i l⟩

def finish (s : State ι Q α) (l : List (Letter R B)) : State ι Q σ :=
  repack (p.last P x s l) (p.close l (p.last P x s l))

def passes (s : State ι Q α) (l : List (Letter R B)) :=
  p.pilot.passes p.localState s.paid l

def calls (s : State ι Q α) (l : List (Letter R B)) :=
  p.pilot.calls p.localState s.paid l

theorem last_cons (s : State ι Q α) (e : Letter R B) (l : List (Letter R B)) :
    p.last P x s (e :: l) = (p.tail e).last P x (p.after P x s e) l := by
  simp only [last, tail, after, first, Machine.likelihood, Machine.finish, mul_assoc]

theorem last_one (s : State ι Q α) (e : Letter R B) :
    p.last P x s [e] = p.after P x s e := by
  simp only [last, after, first, Machine.likelihood, Machine.finish, mul_one]

theorem finish_cons (s : State ι Q α) (e : Letter R B) (l : List (Letter R B)) :
    p.finish P x s (e :: l) = (p.tail e).finish P x (p.after P x s e) l := by
  rw [finish, finish, last_cons]
  rfl

theorem finish_one (s : State ι Q α) (e : Letter R B) :
    p.finish P x s [e] = repack (p.after P x s e) (p.close [e] (p.after P x s e)) := by
  rw [finish, last_one]

theorem passes_cons (s : State ι Q α) (e : Letter R B) (l : List (Letter R B)) :
    p.passes s (e :: l) ↔ (p.first s).keep e ∧ (p.tail e).passes (p.after P x s e) l :=
  Iff.rfl

theorem calls_cons (s : State ι Q α) (e : Letter R B) (l : List (Letter R B)) :
    p.calls s (e :: l) = (p.first s).calls + (p.tail e).calls (p.after P x s e) l :=
  rfl

theorem paid (s : State ι Q α) (l : List (Letter R B)) :
    (p.finish P x s l).paid.length = s.paid.length + p.calls s l :=
  p.pilot.calls_paid _ _ _

variable [Fintype ι] [Fintype R] {L U E : Type*} {Z : U → Type*}
    [Fintype L] [Fintype U] [∀ j, Fintype (Z j)]

def gain (paid : List Q) (ν : Law ι) (X : L → ι → Bool) (D : Records ι U Z)
    (b n : ℝ) : ℝ :=
  decrease (trialLaw P x p.pilot p.localState paid ν p.length)
    Prod.snd (bits Prod.fst X) (pull Prod.fst D) b n

def tests (f : E → Plan ι Q R Y B σ τ S) (allowance : E → ℕ)
    (paid : List Q) (ν : Law ι) (X : L → ι → Bool) (D : Records ι U Z)
    (b n : ℝ) : LiveProgress.Tests E :=
  ⟨allowance, fun e => (f e).gain P x paid ν X D b n⟩

end
end SFM.InformationCost.Plan
