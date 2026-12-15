module

public import SFM.MeasuredSampleRun

/-!
# The full block law at a prior-rule launch

This calculation follows one positive row through a public state.
After a query only the observed sign record is possible. At a signal
the row weight is multiplied by its actual branch probability. A
zero-probability branch makes no demand on the host rule.

The identity includes the whole observation word, the host data at
the end of the block, the resulting paid addresses, the query count
and all check outcomes. The fixed horizon may include padding.
-/

@[expose] public section
namespace SFM.MeasuredSample.Run

open Finset Kernels PolicyTrace Prior
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y Z ι B σ : Type} {S : List Q → Type}
    [Fintype ι] [Fintype R] [Fintype B]
    {h : List Q} {q b : ℕ}
    (P : Problem Ω Code Q A R Y S) (x : ι → Ω)
    (F : Rule ι Q R Y B σ S)

abbrev Statistic (Q R B σ : Type) :=
  List (Letter R B) → σ → List Q → ℕ → Prop → ℝ

/-- The expected value over all words of fixed length at an arbitrary
state. No query, charge or check restriction is imposed in this measure. -/
def batch (s : State ι Q σ) (t : ℕ) (i : ι) (g : Statistic Q R B σ) : ℝ :=
  let M := F.machine P x
  ∑ u : Word R B t,
    let l := List.ofFn u
    let z := M.finish s s.paid l
    M.likelihood P x s s.paid i l *
      g l z.1.data z.2 (M.calls s s.paid l) (M.passes s s.paid l)

theorem batch_zero (s : State ι Q σ) (i : ι) (g : Statistic Q R B σ) :
    batch P x F s 0 i g = g [] s.data s.paid 0 True := by
  simp [batch, Word, Machine.finish, Machine.likelihood, Machine.calls, Machine.passes]

theorem batch_succ (s : State ι Q σ) (t : ℕ) (i : ι) (g : Statistic Q R B σ) :
    batch P x F s (t+1) i g =
      ∑ e : Letter R B, (F.step s).action.prob P x i e *
        batch P x F ((F.step s).advance P x e) t i
          (fun l z h c r => g (e :: l) z h ((F.step s).action.calls + c)
            ((F.step s).action.keep e ∧ r)) := by
  let M := F.machine P x
  let f := fun l => M.likelihood P x s s.paid i l *
    g l (M.finish s s.paid l).1.data (M.finish s s.paid l).2
      (M.calls s s.paid l) (M.passes s s.paid l)
  refine (Prior.sum_words f).trans ?_
  refine sum_congr rfl fun e _ => ?_
  simp only [f, M, batch, Machine.likelihood, Machine.finish, Machine.calls, Machine.passes,
    Rule.machine_act, mul_assoc, mul_sum]
  rfl

variable {F} {put : ℕ → Frame Q R Z S → σ}

omit [Fintype R] [Fintype B] in
private theorem positive {w : ι → ℝ} {i : ι} (hw : ∀ j, 0 ≤ w j) (hi : 0 < w i)
    (put : ℕ → Frame Q R Z S → σ) (t : ℕ) (l : List (Step Q R S))
    (p : Policy Q R Z S h q b) :
    (launch put t l p w).positive :=
  ⟨hw, hi.trans_le (single_le_sum (fun j _ => hw j) (mem_univ i))⟩

private theorem output_batch (hf : Executes F put) (t : ℕ) (l : List (Step Q R S))
    (z : Z) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (i : ι) (hi : 0 < w i)
    (g : Statistic Q R B σ) :
    batch P x F (launch put (t+1) l (h := h) (q := q) (b := b) (.output z) w) (t+1) i g =
      batch P x F (launch put t l (h := h) (q := q) (b := b) (.output z) w) t i
        (fun r => g (.inr (.inl true) :: r)) := by
  rw [batch_succ, hf.step _ _ _ _ (positive hw hi _ _ _ _)]
  simp [Letter, Fintype.sum_sum_type, action, Action.prob, Action.calls, Action.keep,
    Decision.advance, Action.paid, launch, next, frame]

private theorem query_batch (hf : Executes F put) (t : ℕ) (l : List (Step Q R S))
    (a : Q) (k : R → Policy Q R Z S (a :: h) q b)
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (i : ι) (hi : 0 < w i)
    (g : Statistic Q R B σ) :
    let r := reply P (x i) (a :: h)
    let w' := fun j => w j * (if reply P (x j) (a :: h) = r then 1 else 0)
    batch P x F (launch put (t+1) l (.query a k) w) (t+1) i g =
      batch P x F (launch put t (l ++ [.query a r]) (k r) w') t i
        (fun u z h' c pass => g (.inl r :: u) z h' (1+c) pass) := by
  dsimp only
  rw [batch_succ, hf.step _ _ _ _ (positive hw hi _ _ _ _)]
  simp only [Letter, Fintype.sum_sum_type, action, Action.prob, Action.calls, Action.keep,
    Decision.advance, Action.paid, launch, next, zero_mul, sum_const_zero, add_zero,
    true_and]
  rw [sum_eq_single_of_mem (reply P (x i) (a :: h)) (mem_univ _)]
  · simp only [ite_true, one_mul]
    congr 2
  · intro r _ hr
    simp [Ne.symm hr]

private theorem signal_batch (hf : Executes F put) (t : ℕ) (l : List (Step Q R S))
    (a : S h) (k : Bool → Policy Q R Z S h q b)
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (i : ι) (hi : 0 < w i)
    (g : Statistic Q R B σ) :
    batch P x F (launch put (t+1) l (.signal a k) w) (t+1) i g =
      ∑ u : Bool, branch (P.prob (x i) h a) u *
        batch P x F (launch put t (l ++ [.signal h a u]) (k u)
          (fun j => w j * branch (P.prob (x j) h a) u)) t i
            (fun r => g (.inr (.inl u) :: r)) := by
  rw [batch_succ, hf.step _ _ _ _ (positive hw hi _ _ _ _)]
  simp [Letter, Fintype.sum_sum_type, action, Action.prob, Action.calls, Action.keep,
    Decision.advance, Action.paid, launch, next]

/-- The record on a full execution of the remaining policy. -/
def terminal (put : ℕ → Frame Q R Z S → σ) (t : ℕ) (l : List (Step Q R S))
    (h : List Q) (g : Statistic Q R B σ) (z : Trace Q R Z S) : ℝ :=
  let h' := addresses h z.log
  g (word t z.log) (put 0 (done h' ⟨l ++ z.log, z.answer⟩)) h' (calls z.log) True

/-- Padded execution has the original exact path law at every launch on
every row of positive weight. The answer predicate is arbitrary. -/
theorem Executes.block (hf : Executes F put) (valid : Code → Z → Prop)
    (t : ℕ) (l : List (Step Q R S)) (p : Policy Q R Z S h q b) (ht : steps p ≤ t)
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (i : ι) (hi : 0 < w i) (g : Statistic Q R B σ) :
    batch P x F (launch put t l p w) t i g =
      (trial (withAnswer P valid) (x i) p).mean (terminal put t l h g) := by
  induction t generalizing h q b p l w g with
  | zero =>
    cases p with
    | output z =>
      rw [batch_zero, mean_output]
      simp [launch, frame, terminal, word, addresses, calls]
    | query => simp [steps, frame] at ht
    | signal => simp [steps, frame] at ht
  | succ t ih =>
    cases p with
    | output z =>
      rw [output_batch P x hf _ _ _ _ hw i hi, mean_output,
        ih _ _ (by simp [steps, frame, done]) w hw hi, mean_output]
      simp [terminal, word, List.replicate_succ]
    | @query _ q' b' a k =>
      let r := reply P (x i) (a :: h)
      let w' := fun j => w j * (if reply P (x j) (a :: h) = r then 1 else 0)
      have hw' (j : ι) : 0 ≤ w' j := by
        unfold w'
        split <;> simp [hw]
      have hi' : 0 < w' i := by simp [w', r, hi]
      have ht' : steps (k r) ≤ t := by
        refine (steps_le _).trans ?_
        simp only [steps, frame] at ht
        omega
      rw [query_batch P x hf _ _ _ _ _ hw i hi, mean_query]
      rw [ih _ _ ht' w' hw' hi']
      apply congrArg (trial (withAnswer P valid) (x i) (k r)).mean
      funext z
      simp [terminal, Trace.prepend, word_cons, letter, addresses, calls, Step.isQuery,
        List.countP_cons, List.append_assoc, withAnswer, reply, Nat.add_comm]
    | @signal _ q' b' a k =>
      rw [signal_batch P x hf _ _ _ _ _ hw i hi, mean_signal]
      let aux := fun u => (trial (withAnswer P valid) (x i) (k u)).mean
        (fun z => terminal put (t+1) l h g (z.prepend (.signal h a u)))
      have he : mix (P.prob (x i) h a) aux =
          ∑ u : Bool, branch (P.prob (x i) h a) u * aux u := by
        simp [mix, branch]
      refine Eq.trans ?_ he.symm
      apply sum_congr rfl
      intro u _
      have hn (j : ι) : 0 ≤ branch (P.prob (x j) h a) u := by
        cases u <;> simp [branch, (P.bounds (x j) h a).1, (P.bounds (x j) h a).2]
      rcases (hn i).eq_or_lt with hz | hu
      · rw [← hz, zero_mul, zero_mul]
      have ht' : steps (k u) ≤ t := by
        refine (steps_le _).trans ?_
        simp only [steps, frame] at ht
        omega
      rw [ih _ _ ht' _ (fun j => mul_nonneg (hw j) (hn j)) (mul_pos hi hu)]
      apply congrArg (branch (P.prob (x i) h a) u * ·)
      apply congrArg (trial (withAnswer P valid) (x i) (k u)).mean
      funext z
      simp [terminal, Trace.prepend, word_cons, letter, addresses, calls, Step.isQuery,
        List.append_assoc]

end
end SFM.MeasuredSample.Run
