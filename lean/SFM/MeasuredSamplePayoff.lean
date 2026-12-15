module

public import SFM.MeasuredSampleBind
public import SFM.FiniteMenu
public import SFM.PolicyPrefix

/-!
# Payoffs on actual menu transcripts

The output expectation agrees with the exact observation process, both
from the root and at a reached prefix. This makes a sampler returning an
internal index usable before a continuation with a different answer type.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Kernels PolicyTrace FiniteMenu.Simulation
open scoped Classical
noncomputable section

variable {Q I J Y Z : Type} [Fintype Q] {h : List Q} {q b d H : ℕ}
    (M : Menu Q I J) (legal : (Q → ℝ) → Prop) (valid : (Q → ℝ) → Y → Prop)

abbrev Tree {Q I J : Type} (M : Menu Q I J) (Y : Type) :=
  Policy Q (Menu.Signs I) Y M.Label

abbrev Log {Q I J : Type} (M : Menu Q I J) :=
  List (Step Q (Menu.Signs I) M.Label)

/-- Run the same menu with an arbitrary rule for internal answers.
The rule has no effect on the law of the log or the answer. -/
def experiment : Problem {x // legal x} (Q → ℝ) Q (Menu.Signs I) (Menu.Signs I) Y M.Label :=
  withAnswer (M.exactProblem legal) valid

theorem trial_payoff (x : {x // legal x}) (p : Tree M Y h q b) (g : Y → ℝ) :
    (trial (experiment M legal valid) x p).mean (fun z => g z.answer) =
      payoff M x.val g p := by
  induction p with
  | output y => rw [mean_output, payoff]
  | query a next ih => rw [mean_query, payoff]; exact ih _
  | signal s next ih =>
    rw [mean_signal, payoff]
    exact congrArg (mix _) (funext ih)

/-- A reached subroutine has its original expectation conditional on its
launch transcript. There is no conditioning on later checks or stopping. -/
theorem conditional_payoff {h' : List Q} (x : {x // legal x})
    {p : Tree M Y h q b} {c : Tree M Y h' d H} {l : Log M}
    (hr : Reaches (experiment M legal valid) x p l c)
    (hp : 0 < (l.map (factor (experiment M legal valid) x)).prod) (g : Y → ℝ) :
    let μ := trial (experiment M legal valid) x p
    μ.mean (onTail l (fun z => g z.answer)) /
        μ.mean (fun z => if z.log.take l.length = l then 1 else 0) =
      payoff M x.val g c := by
  exact (conditional_tail _ _ hr hp _).trans (trial_payoff M legal valid x c g)

/-- Extra allowance has no effect on the exact output law. -/
theorem payoff_widen (x : Q → ℝ) (g : Y → ℝ) (p : Tree M Y h q b)
    (hq : q ≤ d) (hb : b ≤ H) :
    payoff M x g (widen p hq hb) = payoff M x g p := by
  induction p generalizing d H with
  | output y => rw [widen, payoff, payoff]
  | query a next ih =>
    cases d with
    | zero => omega
    | succ d => rw [widen, payoff, payoff, ih]
  | signal s next ih =>
    cases H with
    | zero => omega
    | succ H =>
      rw [widen, payoff, payoff]
      apply congrArg (mix _)
      funext u
      exact ih _ _ _

/-- A continuation may depend on the entire log. If its expected payoff
is a function of the intermediate answer, only that marginal law is needed. -/
theorem payoff_bind (x : Q → ℝ) (g : Y → ℝ) (p : Tree M Z h q b)
    (k : (l : Log M) → Z → Tree M Y (addresses h l) d H)
    (v : Z → ℝ) (hv : ∀ l z, payoff M x g (k l z) = v z) :
    payoff M x g (bind p k) = payoff M x v p := by
  induction p with
  | @output h q b z =>
    rw [bind, payoff]
    exact (payoff_widen M x g (k [] z) (Nat.le_add_right d q) (Nat.le_add_right H b)).trans
      (hv [] z)
  | @query h _ _ a next ih =>
    rw [bind, payoff, payoff]
    let r := M.restrictSigns (a :: h) (M.signs x)
    exact ih r (fun l z => k (.query a r :: l) z) (fun l => hv (.query a r :: l))
  | @signal h _ _ s next ih =>
    rw [bind, payoff, payoff]
    apply congrArg (mix _)
    funext u
    exact ih u (fun l z => k (.signal h s u :: l) z) (fun l => hv (.signal h s u :: l))

end
end SFM.MeasuredSample
