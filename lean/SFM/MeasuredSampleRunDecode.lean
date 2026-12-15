module

public import SFM.MeasuredSampleRunPosterior
public import SFM.MeasuredSamplePayoff

/-!
# Recovering the transcript and the output law

Conditionally on a public launch state, two actual runs emit the same
word precisely when they have the same complete physical trace.
The output law can therefore be used in the host posterior without
discarding any of the observations of the sampler.
-/

@[expose] public section
namespace SFM.MeasuredSample.Run

open Finset Kernels PolicyTrace Prior FiniteMenu.Simulation
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y Z ι B σ : Type} {S : List Q → Type}
    {h : List Q} {q b t k T : ℕ}

private theorem first (t : ℕ) (e : Step Q R S) (l : List (Step Q R S)) :
    word (B := B) t (e :: l) = letter e :: word (t-1) l := by
  cases t with
  | zero => simp [word]
  | succ t => exact word_cons _ _ _

theorem word_inj {P : Problem Ω Code Q A R Y S} {x y : Ω} {p : Policy Q R Y S h q b}
    {z w : Trace Q R Y S} (hz : Follows P x p z) (hw : Follows P y p w)
    (he : word (B := B) t z.log = word t w.log) : z = w := by
  induction hz generalizing w t with
  | output _ => cases hw; rfl
  | query a next tail ih =>
    cases hw with
    | query _ _ tail' =>
      simp only [Trace.prepend, first, letter, List.cons.injEq, Sum.inl.injEq] at he
      rw [← he.1] at tail'
      rw [ih tail' he.2, he.1]
  | signal s next u tail ih =>
    cases hw with
    | signal _ _ v tail' =>
      simp only [Trace.prepend, first, letter, List.cons.injEq, Sum.inr.injEq, Sum.inl.injEq] at he
      obtain ⟨rfl, he⟩ := he
      rw [ih tail' he]

variable {I J : Type} [Fintype Q] [Fintype I] [Fintype ι] [Fintype B]
    (M : Menu Q I J) (legal : (Q → ℝ) → Prop)
    {F : Rule ι Q (Menu.Signs I) Q B σ M.Label}
    {put : ℕ → Frame Q (Menu.Signs I) Z M.Label → σ}
    (π : Law {x // legal x} ι) (z : σ)

/-- A terminal statistic that reads the decoded output can be evaluated
by the sampler's payoff formula. The statistic may depend on the prior row. -/
theorem Executes.conditional_payoff (hf : Executes F put)
    (a : Point ι (Menu.Signs I) B T) (ht : t ≤ T)
    (ha : 0 < ((F.machine (M.exactProblem legal) π.sample).law (M.exactProblem legal) π
      (State.initial π z) T).p a)
    (hk : t + k ≤ T) (l : Log M) (p : Tree M Z h q b)
    (hp : steps p ≤ k) (w : ι → ℝ)
    (he : F.read (M.exactProblem legal) π z ((List.ofFn a.2).take t) = launch put k l p w)
    (g : ι → Statistic Q (Menu.Signs I) B σ) (v : ι → Z → ℝ)
    (hg : ∀ i r, terminal put k l h (g i) r = v i r.answer) :
    let P := M.exactProblem legal
    let N := F.machine P π.sample
    let u := State.initial (Q := Q) π z
    Resample.posterior (N.law P π u T) ((N.history P π u T).info t)
      (fun j => replay P π.sample F (launch put k l p w) (segment t k j) (g j.1)) a =
      ∑ i, (N.atNode P π u a ht ha).p i * payoff M (π.sample i).val (v i) p := by
  dsimp only
  rw [hf.conditional (M.exactProblem legal) π z (fun _ _ => True) a ht ha hk l p hp w he g]
  refine sum_congr rfl fun i _ => ?_
  rw [show terminal put k l h (g i) = fun r => v i r.answer from funext (hg i)]
  exact congrArg (_ * ·) (trial_payoff M legal (fun _ _ => True) (π.sample i) p (v i))

end
end SFM.MeasuredSample.Run
