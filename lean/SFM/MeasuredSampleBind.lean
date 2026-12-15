module

public import SFM.PolicyTrace

/-!
# Calling a measured subroutine

A subroutine returns an auxiliary value. Its caller receives this value and
its entire chronological transcript, including the observed signs and
signal bits. The continuation is indexed by exactly the paid addresses
at that point. The caller receives neither a hidden threshold nor any
padding bits. The two query bounds and two signal bounds add separately.

The execution identity holds for every statistic of the complete physical
trace. Validity of an intermediate answer plays no role in the identity.
-/

@[expose] public section

namespace SFM.MeasuredSample

open Kernels PolicyTrace
noncomputable section

variable {Ω Code Q A R Y Z : Type} {S : List Q → Type}
    {h : List Q} {q b d H : ℕ}

/-- Read a chronological log and maintain the most recent query first. -/
def addresses (h : List Q) : List (Step Q R S) → List Q
  | [] => h
  | .query a _ :: l => addresses (a :: h) l
  | .signal _ _ _ :: l => addresses h l

theorem addresses_append (h : List Q) (l r : List (Step Q R S)) :
    addresses h (l ++ r) = addresses (addresses h l) r := by
  induction l generalizing h with
  | nil => rfl
  | cons e l ih => cases e <;> simp only [List.cons_append, addresses, ih]

theorem addresses_length (h : List Q) (l : List (Step Q R S)) :
    (addresses h l).length = h.length + calls l := by
  induction l generalizing h with
  | nil => simp [addresses, calls]
  | cons e l ih =>
    cases e <;> simp [addresses, ih, calls, List.countP_cons, Step.isQuery]
    omega

theorem addresses_extend (h : List Q) (l : List (Step Q R S)) :
    ∃ t : List Q, addresses h l = t ++ h := by
  induction l generalizing h with
  | nil => exact ⟨[], rfl⟩
  | cons e l ih =>
    cases e with
    | query a _ =>
      obtain ⟨t, ht⟩ := ih (a :: h)
      exact ⟨t ++ [a], by simp only [addresses, ht, List.append_assoc, List.singleton_append]⟩
    | signal _ _ _ => exact ih h

theorem mem_addresses {a : Q} (ha : a ∈ h) (l : List (Step Q R S)) :
    a ∈ addresses h l := by
  obtain ⟨t, ht⟩ := addresses_extend h l
  rw [ht]
  exact List.mem_append_right _ ha

/-- Preserve observation and signal laws while changing the answer type. -/
def withAnswer (P : Problem Ω Code Q A R Y S) (valid : Code → Z → Prop) :
    Problem Ω Code Q A R Z S where
  tag := P.tag
  obs := P.obs
  start := P.start
  start_eq := P.start_eq
  read := P.read
  valid := valid
  prob := P.prob
  bounds := P.bounds

/-- Enlarge both allowances without asking an extra question. -/
def widen : {h : List Q} → {q b d H : ℕ} →
    Policy Q R Z S h q b → q ≤ d → b ≤ H → Policy Q R Z S h d H
  | _, _, _, _, _, .output z, _, _ => .output z
  | _, _, _, 0, _, .query _ _, hq, _ => False.elim (Nat.not_succ_le_zero _ hq)
  | _, _, _, _ + 1, _, .query a next, hq, hb =>
    .query a (fun r => widen (next r) (Nat.le_of_succ_le_succ hq) hb)
  | _, _, _, _, 0, .signal _ _, _, hb => False.elim (Nat.not_succ_le_zero _ hb)
  | _, _, _, _, _ + 1, .signal s next, hq, hb =>
    .signal s (fun u => widen (next u) hq (Nat.le_of_succ_le_succ hb))

theorem trial_widen (P : Problem Ω Code Q A R Z S) (x : Ω)
    (p : Policy Q R Z S h q b) (hq : q ≤ d) (hb : b ≤ H) (g : Trace Q R Z S → ℝ) :
    (trial P x (widen p hq hb)).mean g = (trial P x p).mean g := by
  induction p generalizing d H g with
  | output z => rw [widen, mean_output, mean_output]
  | query a next ih =>
    cases d with
    | zero => omega
    | succ d => rw [widen, mean_query, mean_query, ih]
  | signal s next ih =>
    cases H with
    | zero => omega
    | succ H =>
      rw [widen, mean_signal, mean_signal]
      apply congrArg (mix _)
      funext u
      exact ih _ _ _ _

/-- The second stage can use every observed reply and the exact paid set. -/
def bind : {h : List Q} → {q b : ℕ} →
    Policy Q R Z S h q b →
    ((l : List (Step Q R S)) → Z → Policy Q R Y S (addresses h l) d H) →
    Policy Q R Y S h (d + q) (H + b)
  | _, q, b, .output z, k => widen (k [] z) (Nat.le_add_right d q) (Nat.le_add_right H b)
  | _, _, _, .query a next, k =>
    .query a (fun r => bind (next r) (fun l z => k (.query a r :: l) z))
  | h, _, _, .signal s next, k =>
    .signal s (fun u => bind (next u) (fun l z => k (.signal h s u :: l) z))

theorem trial_bind (P : Problem Ω Code Q A R Y S) (valid : Code → Z → Prop)
    (x : Ω) (p : Policy Q R Z S h q b)
    (k : (l : List (Step Q R S)) → Z → Policy Q R Y S (addresses h l) d H)
    (g : Trace Q R Y S → ℝ) :
    (trial P x (bind p k)).mean g =
      (trial (withAnswer P valid) x p).mean (fun z =>
        (trial P x (k z.log z.answer)).mean (fun w => g ⟨z.log ++ w.log, w.answer⟩)) := by
  induction p generalizing g with
  | @output h q b z =>
    rw [bind, mean_output]
    exact trial_widen P x (k [] z) (Nat.le_add_right d q) (Nat.le_add_right H b) g
  | @query h _ _ a next ih =>
    rw [bind, mean_query, mean_query]
    let r := reply P x (a :: h)
    exact ih r (fun l z => k (.query a r :: l) z) (fun z => g (z.prepend (.query a r)))
  | @signal h _ _ s next ih =>
    rw [bind, mean_signal, mean_signal]
    apply congrArg (mix _)
    funext u
    exact ih u (fun l z => k (.signal h s u :: l) z) (fun z => g (z.prepend (.signal h s u)))

end
end SFM.MeasuredSample
