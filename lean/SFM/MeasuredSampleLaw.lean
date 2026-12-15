module

public import SFM.MeasuredSamplePaths
public import SFM.MeasuredSampleCalibration

/-!
# The physical trial and its conditional law

The trial uses the actual signs and ratio kernels. For the absolute
pilot its first output is the calibration value of a paid expression.
Conditional on any value of positive probability, the distribution
of the second output is exactly the signed bucket sample at that value.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels PolicyTrace SampleGrid Bucket
open scoped Classical
noncomputable section

abbrev Input (α : Type) [DecidableEq α] := {f : Table α // IsSubmodular f}

variable {α β δ : Type} [Fintype α] [DecidableEq α]
    {h : History α} {q b : ℕ} {D : Decoder α β} {G : Forms α}
    {s : Table α → Program α β} {p : Strategy G D h q b}

/-- The actual trial, prior to decoding the measured expression. -/
def physical (p : Strategy G D h q b) (x : Input α) :=
  trial (experiment (FiniteMenu.menu G) IsSubmodular (fun _ (_ : D.Code) => True))
    x (p (FiniteMenu.observe G x.val h))

def decoded (p : Strategy G D h q b) (x : Input α) (u : Bits b) : β :=
  D.eval x.val ((physical p x).sample u).answer

def expectation (p : Strategy G D h q b) (x : Input α) (g : β → ℝ) : ℝ :=
  (physical p x).mean fun z => g (D.eval x.val z.answer)

theorem Realizes.mean (hp : Realizes D s p) (x : Input α) (g : β → ℝ) :
    expectation p x g = Program.mean x.val g (s x.val) :=
  (trial_payoff _ _ _ x _ (fun c => g (D.eval x.val c))).trans ((hp.2 _ x.property).1 g)

theorem Realizes.path (hp : Realizes D s p) (x : Input α) {T : β → Prop}
    (ht : Bucket.Every x.val T (s x.val)) (u : Bits b) :
    T (decoded p x u) := by
  have he := (hp.2 x.val x.property).2 T ht
  exact he.follows (PolicyTrace.follows
    (experiment (FiniteMenu.menu G) IsSubmodular (fun _ (_ : D.Code) => True)) x _ u)

theorem Realizes.paid (hp : Realizes D s p) (x : Input α) (u : Bits b) :
    let z := (physical p x).sample u
    D.paid (addresses h z.log) z.answer :=
  (hp.1 _).follows (PolicyTrace.follows
    (experiment (FiniteMenu.menu G) IsSubmodular (fun _ (_ : D.Code) => True)) x _ u)

theorem Realizes.caps (hp : Realizes D s p) (x : Input α) (u : Bits b) :
    let z := (physical p x).sample u
    calls z.log ≤ q ∧ signals z.log ≤ b ∧ D.paid (addresses h z.log) z.answer := by
  have hz := PolicyTrace.follows
    (experiment (FiniteMenu.menu G) IsSubmodular (fun _ (_ : D.Code) => True)) x
    (p (FiniteMenu.observe G x.val h)) u
  exact ⟨hz.caps.1, hz.caps.2, hp.paid x u⟩

namespace Pilot

variable [LinearOrder δ] {r : α ↪ δ} {L R k J : ℕ}
    {a : Strategy G (report α (Mark α)) h q b}

def Law (a : Strategy G (report α (Mark α)) h q b) (r : α ↪ δ) (L R k J : ℕ) :=
  Realizes (report α (Mark α)) (fun _ => Bucket.pilot r L R k J) a

def probability (a : Strategy G (report α (Mark α)) h q b) (x : Input α) (M : ℝ) :=
  expectation a x fun z => if z.1 = M then 1 else 0

def conditional (a : Strategy G (report α (Mark α)) h q b) (x : Input α)
    (M : ℝ) (g : Mark α → ℝ) :=
  (expectation a x fun z => if z.1 = M then g z.2 else 0) / probability a x M

theorem Law.marginal (ha : Law a r L R k J) (x : Input α) (g : ℝ → ℝ) :
    expectation a x (fun z => g z.1) = Program.mean x.val g (calibrate α L R k) := by
  rw [Realizes.mean ha]
  simp only [Bucket.pilot, Program.mean_bind, Program.mean, mean_const]

theorem Law.joint (ha : Law a r L R k J) (x : Input α) (M : ℝ) (g : Mark α → ℝ) :
    (expectation a x fun z => if z.1 = M then g z.2 else 0) =
      probability a x M * Program.mean x.val g (Bucket.sample (tieRank r) L J M) := by
  unfold probability
  rw [ha.marginal x (fun z => if z = M then 1 else 0), Realizes.mean ha]
  simp only [Bucket.pilot, Program.mean_bind, Program.mean]
  rw [← mean_right]
  apply congrArg (fun a => Program.mean x.val a (calibrate α L R k))
  funext m
  by_cases he : m = M
  · simp [he]
  · simp only [ite_eq_right he, zero_mul, mean_zero]

theorem Law.conditional (ha : Law a r L R k J) (x : Input α) {M : ℝ}
    (hp : 0 < probability a x M) (g : Mark α → ℝ) :
    Pilot.conditional a x M g = Program.mean x.val g (Bucket.sample (tieRank r) L J M) := by
  rw [Pilot.conditional, ha.joint, mul_div_cancel_left₀ _ hp.ne']

end Pilot
end
end SFM.MeasuredSample
