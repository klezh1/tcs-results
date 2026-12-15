module

public import SFM.PolicyTrace
public import SFM.Resample
public import Mathlib.Data.Fintype.Sum

/-!
# One step of the strategy for a finite prior

The analyst works with a finite list of possible inputs. Entries of the
list may repeat. All branch weights below are unnormalized. In particular
a branch of probability zero requires neither a posterior nor a nonempty
set of compatible inputs.

There are four possible operations. Only a query and a supported signal
survive in the policy. An independent choice is fixed by averaging at the
current weights. A virtual check continues on success without reading the
check, and gives no credit for worlds on which it fails.
-/

@[expose] public section
namespace SFM.Prior
open Finset Kernels
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B : Type} {S : List Q → Type} [Fintype B]
  {h : List Q} {d H : ℕ}

/-- The transcript records a reply, a bit, or a disclosed random choice. -/
abbrev Letter (R B : Type) := R ⊕ (Bool ⊕ B)

/-- The test in a virtual check may refer to the hidden row. Its result
does not enter a physical transition. -/
inductive Action (ι Q B : Type) [Fintype B] (S : List Q → Type) (h : List Q)
  | ask (q : Q)
  | signal (s : S h)
  | draw (μ : Resample.Law B)
  | check (ok : ι → Bool)

namespace Action

def paid : Action ι Q B S h → List Q
  | .ask q => q :: h
  | _ => h

def calls : Action ι Q B S h → ℕ
  | .ask _ => 1
  | _ => 0

def coins : Action ι Q B S h → ℕ
  | .signal _ => 1
  | _ => 0

theorem coins_le (a : Action ι Q B S h) : a.coins ≤ 1 := by cases a <;> simp [coins]

theorem length_paid (a : Action ι Q B S h) : a.paid.length = h.length + a.calls := by
  cases a <;> simp [paid, calls]

/-- Check failures occur in the analytical law. No other letter loses
credit at this step, including a false outcome of a genuine signal. -/
def keep : Action ι Q B S h → Letter R B → Bool
  | .check _, .inr (.inl b) => b
  | _, _ => true

variable (P : Problem Ω Code Q A R Y S) (x : ι → Ω)

/-- The exact observation kernel, before any rounding. -/
def prob : Action ι Q B S h → ι → Letter R B → ℝ
  | .ask q, i, .inl r => if PolicyTrace.reply P (x i) (q :: h) = r then 1 else 0
  | .signal s, i, .inr (.inl b) => PolicyTrace.branch (P.prob (x i) h s) b
  | .draw μ, _, .inr (.inr b) => μ.p b
  | .check ok, i, .inr (.inl b) => if ok i = b then 1 else 0
  | _, _, _ => 0

theorem nonneg (a : Action ι Q B S h) (i : ι) (e : Letter R B) :
    0 ≤ a.prob P x i e := by
  rcases e with r | b | u
  · cases a <;> simp [prob]
    split <;> simp
  · cases a with
    | signal s =>
      cases b <;> simp [prob, PolicyTrace.branch, (P.bounds (x i) h s).1,
        (P.bounds (x i) h s).2]
    | check ok =>
      simp only [prob]
      split <;> simp
    | _ => simp [prob]
  · cases a with
    | draw μ => exact μ.nonneg _
    | _ => simp [prob]

variable [Fintype R]

theorem total (a : Action ι Q B S h) (i : ι) :
    ∑ e : Letter R B, a.prob P x i e = 1 := by
  cases a with
  | ask q => simp [Letter, Fintype.sum_sum_type, prob]
  | signal s =>
    simp [Letter, Fintype.sum_sum_type, prob, PolicyTrace.branch]
  | draw μ => simp [Letter, Fintype.sum_sum_type, prob, μ.total]
  | check ok => simp [Letter, Fintype.sum_sum_type, prob]

/-- The branch likelihood counted toward success. An abort or a query
beyond budget contributes zero even if its continuation guesses correctly. -/
def credit (a : Action ι Q B S h) (d : ℕ) (i : ι) (e : Letter R B) : ℝ :=
  if a.calls ≤ d ∧ a.keep e then a.prob P x i e else 0

omit [Fintype R] in
theorem credit_nonneg (a : Action ι Q B S h) (d : ℕ) (i : ι) (e : Letter R B) :
    0 ≤ a.credit P x d i e := by
  unfold credit
  split
  · exact a.nonneg P x i e
  · exact le_rfl

def actual (a : Action ι Q B S h) (d : ℕ) (i : ι) (f : Letter R B → ℝ) : ℝ :=
  ∑ e, a.credit P x d i e * f e

theorem actual_ask (q : Q) (d : ℕ) (i : ι) (f : Letter R B → ℝ) :
    (ask (ι := ι) (S := S) (h := h) q).actual P x (d+1) i f =
      f (.inl (PolicyTrace.reply P (x i) (q :: h))) := by
  simp [actual, Letter, Fintype.sum_sum_type, credit, calls, keep, prob, ite_mul]

theorem actual_signal (s : S h) (d : ℕ) (i : ι) (f : Letter R B → ℝ) :
    (signal s).actual P x d i f =
      mix (P.prob (x i) h s) (fun b => f (.inr (.inl b))) := by
  simp [actual, Letter, Fintype.sum_sum_type, credit, calls, keep,
    prob, PolicyTrace.branch, mix]

theorem actual_draw (μ : Resample.Law B) (d : ℕ) (i : ι) (f : Letter R B → ℝ) :
    (draw (h := h) μ).actual P x d i f = ∑ j, μ.p j * f (.inr (.inr j)) := by
  simp [actual, Letter, Fintype.sum_sum_type, credit, calls, keep, prob]

theorem actual_check (ok : ι → Bool) (d : ℕ) (i : ι) (f : Letter R B → ℝ) :
    (check (h := h) ok).actual P x d i f =
      if ok i then f (.inr (.inl true)) else 0 := by
  cases he : ok i <;>
    simp [actual, Letter, Fintype.sum_sum_type, credit, calls, keep, prob, he]

end Action

end
end SFM.Prior
