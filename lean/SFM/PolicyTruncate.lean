module

public import SFM.PolicyTrace

/-!
# Cutting an extended policy to a physical query budget

The extended policy may finish its last batch for accounting. The
implemented policy returns a fixed answer if its next query would exceed
the physical cap. Its entire execution law is the image of the extended
law under this trace operation. A discarded suffix may have many signal
branches, so the two policies need not give the same weight to the same
padded bit string.
-/

@[expose] public section

namespace SFM.PolicyTrace

open Finset Kernels
open scoped Classical

noncomputable section

variable {Ω Code Q A R Y : Type} {S : List Q → Type}
    {κ ι : Type} {h : List Q} {D H : ℕ}

/-- This operation uses only the remaining physical query count.
The extended policy retains its reply and signal menus. -/
def truncate (y : Y) : {h : List Q} → {D H : ℕ} →
    Policy Q R Y S h D H → (d : ℕ) → Policy Q R Y S h d H
  | _, _, _, .output z, _ => .output z
  | _, _, _, .query _ _, 0 => .output y
  | _, _, _, .query q next, d+1 => .query q (fun r => truncate y (next r) d)
  | _, _, _, .signal s next, d => .signal s (fun b => truncate y (next b) d)

def clip (y z : Y) : List (Step Q R S) → ℕ → Trace Q R Y S
  | [], _ => ⟨[], z⟩
  | .query _ _ :: _, 0 => ⟨[], y⟩
  | .query q r :: l, d+1 => (clip y z l d).prepend (.query q r)
  | .signal h s b :: l, d => (clip y z l d).prepend (.signal h s b)

/-- Keep the log up to the first disallowed query. If that happens,
replace the answer by the fallback without consulting the suffix. -/
def cutTrace (y : Y) (d : ℕ) (z : Trace Q R Y S) : Trace Q R Y S :=
  clip y z.answer z.log d

theorem cutTrace_eq (y : Y) (d : ℕ) (z : Trace Q R Y S) (hc : calls z.log ≤ d) :
    cutTrace y d z = z := by
  obtain ⟨l, w⟩ := z
  change calls l ≤ d at hc
  change clip y w l d = ⟨l, w⟩
  induction l generalizing d with
  | nil => rfl
  | cons e l ih =>
    cases e with
    | query q r =>
      simp only [calls, List.countP_cons, Step.isQuery, ite_true] at hc
      cases d with
      | zero => omega
      | succ d => rw [clip, ih d (by unfold calls; omega)]; rfl
    | signal h s b =>
      rw [clip, ih d (by simpa [calls, Step.isQuery] using hc)]
      rfl

variable (P : Problem Ω Code Q A R Y S)

/-- The pushforward identity holds for every real-valued statistic of
the physical trace. It includes the original input-dependent signal law. -/
theorem trial_truncate (x : Ω) (y : Y) (p : Policy Q R Y S h D H) (d : ℕ)
    (f : Trace Q R Y S → ℝ) :
    (trial P x (truncate y p d)).mean f =
      (trial P x p).mean (fun z => f (cutTrace y d z)) := by
  induction p generalizing d f with
  | output z => rw [truncate, mean_output, mean_output]; rfl
  | @query h d' H q next ih =>
    cases d with
    | zero =>
      rw [truncate, mean_output, mean_query]
      simp only [cutTrace, Trace.prepend, clip, Law.mean, ← sum_mul, Law.total, one_mul]
    | succ d =>
      rw [truncate, mean_query, mean_query, ih]
      rfl
  | signal s next ih =>
    rw [truncate, mean_signal, mean_signal]
    apply congrArg (mix _)
    funext b
    rw [ih]
    rfl

variable [Fintype ι] [Fintype κ]
    (π : Law Ω ι) (μ : Law (Policy Q R Y S [] D H) κ)

/-- Keep the independent choice and truncate each policy once. -/
def truncateLaw (y : Y) (d : ℕ) : Law (Policy Q R Y S [] d H) κ where
  sample := fun k => truncate y (μ.sample k) d
  weight := μ.weight
  nonneg := μ.nonneg
  total := μ.total

def cutOutcome (y : Y) (d : ℕ) (w : Outcome κ Ω Q R Y S) : Outcome κ Ω Q R Y S :=
  ⟨w.choice, w.input, cutTrace y d w.path⟩

omit [Fintype κ] in
theorem cutOutcome_eq (y : Y) (d : ℕ) (w : Outcome κ Ω Q R Y S)
    (hc : calls w.path.log ≤ d) : cutOutcome y d w = w := by
  rw [cutOutcome, cutTrace_eq y d _ hc]

theorem joint_truncate (y : Y) (d : ℕ) (f : Outcome κ Ω Q R Y S → ℝ) :
    (joint P π (truncateLaw μ y d)).mean f =
      (joint P π μ).mean (fun w => f (cutOutcome y d w)) := by
  rw [joint_mean, joint_mean]
  refine sum_congr rfl fun k _ => ?_
  change μ.weight k * _ = μ.weight k * _
  apply congrArg (μ.weight k * ·)
  apply congrArg π.mean
  funext x
  exact trial_truncate P x y (μ.sample k) d (fun z => f ⟨k, x, z⟩)

end
end SFM.PolicyTrace
