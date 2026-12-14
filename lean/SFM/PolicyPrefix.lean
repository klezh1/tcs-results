module

public import SFM.PolicyTrace

/-!
# The conditional law of a continuation

Fix the policy index and input. Query replies are then deterministic,
but future signals still have their prescribed input-dependent laws.
The mass of an observed prefix factors from every statistic of the
remaining run. The proof integrates the actual signal branches and
allows prefixes of probability zero in the undivided identity.
-/

@[expose] public section

namespace SFM.PolicyTrace

open Kernels
open scoped Classical

noncomputable section

variable {Ω Code Q A R Y : Type} {S : List Q → Type}

/-- Structural reachability of a continuation, with no positivity
condition on the observed signal bits. -/
inductive Reaches (P : Problem Ω Code Q A R Y S) (x : Ω) :
    {h : List Q} → {D H : ℕ} → Policy Q R Y S h D H → List (Step Q R S) →
      {k : List Q} → {d B : ℕ} → Policy Q R Y S k d B → Prop
  | here {h D H} (p : Policy Q R Y S h D H) : Reaches P x p [] p
  | query {h D H} (q : Q) (next : R → Policy Q R Y S (q :: h) D H)
      {l k d B} {c : Policy Q R Y S k d B}
      (tail : Reaches P x (next (reply P x (q :: h))) l c) :
      Reaches P x (.query q next) (.query q (reply P x (q :: h)) :: l) c
  | signal {h D H} (s : S h) (next : Bool → Policy Q R Y S h D H)
      (b : Bool) {l k d B} {c : Policy Q R Y S k d B}
      (tail : Reaches P x (next b) l c) :
      Reaches P x (.signal s next) (.signal h s b :: l) c

/-- A suffix statistic restricted to runs with this recorded prefix. -/
def onTail (l : List (Step Q R S)) (f : Trace Q R Y S → ℝ) (z : Trace Q R Y S) : ℝ :=
  if z.log.take l.length = l then f ⟨z.log.drop l.length, z.answer⟩ else 0

theorem onTail_cons (e e' : Step Q R S) (l : List (Step Q R S))
    (f : Trace Q R Y S → ℝ) (z : Trace Q R Y S) :
    onTail (e :: l) f (z.prepend e') = if e' = e then onTail l f z else 0 := by
  by_cases h : e' = e <;> simp [onTail, Trace.prepend, h]

variable (P : Problem Ω Code Q A R Y S) (x : Ω)
    {h k : List Q} {D H d B : ℕ} {p : Policy Q R Y S h D H}
    {c : Policy Q R Y S k d B} {l : List (Step Q R S)}

/-- Every prefix of a genuine run reaches a continuation generating
the remaining steps, including the terminal prefix. -/
theorem reached_at {z : Trace Q R Y S} (hz : Follows P x p z) (t : ℕ) :
    ∃ k d B, ∃ c : Policy Q R Y S k d B,
      Reaches P x p (z.log.take t) c ∧ Follows P x c ⟨z.log.drop t, z.answer⟩ := by
  induction hz generalizing t with
  | output y =>
    simp only [List.take_nil, List.drop_nil]
    exact ⟨_, _, _, _, .here _, .output y⟩
  | query q next tail ih =>
    cases t with
    | zero => exact ⟨_, _, _, _, .here _, .query q next tail⟩
    | succ t =>
      obtain ⟨k, d, B, c, hc, hrun⟩ := ih t
      exact ⟨k, d, B, c, .query q next hc, hrun⟩
  | signal s next b tail ih =>
    cases t with
    | zero => exact ⟨_, _, _, _, .here _, .signal s next b tail⟩
    | succ t =>
      obtain ⟨k, d, B, c, hc, hrun⟩ := ih t
      exact ⟨k, d, B, c, .signal s next b hc, hrun⟩

private theorem mean_zero (p : Policy Q R Y S h D H) : (trial P x p).mean (fun _ => 0) = 0 := by
  simp [Law.mean]

/-- The prefix likelihood is exactly the product of its transition
probabilities. The continuation carries the whole remaining law. -/
theorem prefix_tail (hr : Reaches P x p l c) (f : Trace Q R Y S → ℝ) :
    (trial P x p).mean (onTail l f) =
      (l.map (factor P x)).prod * (trial P x c).mean f := by
  induction hr with
  | here p =>
    have h : onTail [] f = f := by
      funext z
      simp [onTail]
    simp [h]
  | query q next tail ih =>
    rw [mean_query]
    simp only [onTail_cons, ite_true, ih, List.map_cons, List.prod_cons, factor, one_mul]
  | signal s next b tail ih =>
    rw [mean_signal]
    cases b <;> simp [mix, onTail_cons, factor, branch, ih, mul_assoc, mean_zero]

theorem prefix_mass (hr : Reaches P x p l c) :
    (trial P x p).mean (fun z => if z.log.take l.length = l then 1 else 0) =
      (l.map (factor P x)).prod := by
  have he : (trial P x c).mean (fun _ => 1) = 1 := by
    simp [Law.mean, Law.total]
  have h := prefix_tail P x hr (fun _ => 1)
  rw [he, mul_one] at h
  exact h

/-- At a positive prefix the suffix is a fresh execution of the reached
continuation, even when its choice depended on all earlier outcomes. -/
theorem conditional_tail (hr : Reaches P x p l c) (hpos : 0 < (l.map (factor P x)).prod)
    (f : Trace Q R Y S → ℝ) :
    (trial P x p).mean (onTail l f) /
        (trial P x p).mean (fun z => if z.log.take l.length = l then 1 else 0) =
      (trial P x c).mean f := by
  rw [prefix_tail P x hr, prefix_mass P x hr, mul_div_cancel_left₀ _ hpos.ne']

end
end SFM.PolicyTrace
