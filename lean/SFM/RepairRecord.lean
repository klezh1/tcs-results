module

public import SFM.RepairSparse
public import SFM.MeasuredSampleBind

/-!
# Rebuilding adaptive records without resampling cached pilots

Only the named records are replaced. Each builder is a physical
policy, receiving the real paid address history. Every call and signal
is charged on every branch, including failed calibrations. The error
estimate is for each fixed input and each starting history at which
the other records are valid. It charges no probability for the reuse
of an existing record.
-/

@[expose] public section
namespace SFM.Repair

open Finset Kernels PolicyTrace MeasuredSample
open scoped Classical
noncomputable section

variable {Q R Ω Code A ι B : Type} {S : List Q → Type} {q b : ℕ}

def loss (good : Prop) : ℝ := if good then 0 else 1

private theorem mean_one_bound {T J : Type} [Fintype J] (μ : Law T J) (ok : T → Prop) :
    μ.mean (fun z => loss (ok z)) ≤ 1 := by
  refine le_trans ?_ μ.total.le
  apply sum_le_sum
  intro i _
  simp only [loss]
  split
  · rw [mul_zero]
    exact μ.nonneg _
  rw [mul_one]

private theorem mean_step {T J : Type} [Fintype J] (μ : Law T J)
    {f g : T → ℝ} {c : ℝ} (h : ∀ z, f z ≤ g z + c) :
    μ.mean f ≤ μ.mean g + c := by
  calc
    _ ≤ ∑ i, μ.weight i * (g (μ.sample i) + c) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (μ.nonneg _)
    _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, μ.total, one_mul, Law.mean]

/-- Builders may select different continuations after each reply.
Their independent binary outcomes and input-dependent ratios are
governed by the problem's original kernel. -/
abbrev Builder (ι Q R B : Type) (S : List Q → Type) (q b : ℕ) :=
  ι → (h : List Q) → Policy Q R B S h q b

variable [DecidableEq ι] (build : Builder ι Q R B S q b)

/-- A temporary table of records is private to the policy. No virtual
calibration bit is ever consulted by this routine. -/
def rebuild :
    (l : List ι) → (h : List Q) → (ι → B) →
    Policy Q R (ι → B) S h (q * l.length) (b * l.length)
  | [], _, old => .output old
  | i :: l, h, old => MeasuredSample.bind (build i h)
      (fun log z => rebuild l (addresses h log) (Function.update old i z))

variable (P : Problem Ω Code Q A R (ι → B) S) (w : Ω)

/-- Validity can require the availability of actual paid addresses
in addition to the numerical requirements on a pilot. -/
def Persistent (ok : ι → List Q → B → Prop) : Prop :=
  ∀ i h k z, h ⊆ k → ok i h z → ok i k z

def risk (ok : ι → List Q → B → Prop) (i : ι) (h : List Q) : ℝ :=
  (trial (withAnswer P (fun _ (_ : B) => True)) w (build i h)).mean fun z =>
    loss (ok i (addresses h z.log) z.answer)

def bad (ok : ι → List Q → B → Prop) (h : List Q) (z : Trace Q R (ι → B) S) : ℝ :=
  loss (∀ i, ok i (addresses h z.log) (z.answer i))

/-- The failure allowance is for calls made now. It need only hold
at extensions of the starting history. It need not be independent
of an earlier choice of which records to replace. -/
theorem rebuild_error {ε : ℝ} (hε : 0 ≤ ε) (ok : ι → List Q → B → Prop)
    (hkeep : Persistent ok) (l : List ι) (h : List Q) (old : ι → B)
    (hc : ∀ i ∉ l, ok i h (old i))
    (hf : ∀ i ∈ l, ∀ k, h ⊆ k → risk build P w ok i k ≤ ε) :
    (trial P w (rebuild build l h old)).mean (bad ok h) ≤ (l.length : ℝ) * ε := by
  induction l generalizing h old with
  | nil =>
    have h₀ : ∀ i, ok i h (old i) := fun i => hc i (by simp)
    rw [rebuild, mean_output]
    simp [bad, addresses, loss, h₀]
  | cons i l ih =>
    rw [rebuild, trial_bind P (fun _ (_ : B) => True)]
    have hbound := hf i List.mem_cons_self h (fun _ hx => hx)
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    refine le_trans ?_ (add_le_add_left hbound (l.length * ε))
    unfold risk
    refine mean_step (trial (withAnswer P (fun _ (_ : B) => True)) w (build i h)) ?_
    intro z
    have hext : h ⊆ addresses h z.log := fun _ hi => mem_addresses hi _
    by_cases hz : ok i (addresses h z.log) z.answer
    · rw [show loss (ok i (addresses h z.log) z.answer) = 0 from ite_eq_left hz, zero_add]
      have hon (j : ι) (hj : j ∉ l) : ok j (addresses h z.log) (Function.update old i z.answer j) := by
        by_cases hji : j = i
        · subst j
          simpa using hz
        rw [Function.update_of_ne hji]
        exact hkeep j _ _ _ hext (hc j (by simp [hji, hj]))
      have htail (j : ι) (hj : j ∈ l) (k : List Q) (hk : addresses h z.log ⊆ k) :
          risk build P w ok j k ≤ ε :=
        hf j (List.mem_cons_of_mem i hj) k (fun _ ha => hk (hext ha))
      simp only [bad, addresses_append]
      exact ih _ _ hon htail
    · rw [show loss (ok i (addresses h z.log) z.answer) = 1 from ite_eq_right hz]
      exact le_trans (mean_one_bound (trial P w (rebuild build l (addresses h z.log)
        (Function.update old i z.answer))) (fun y =>
        ∀ j, ok j (addresses h (z.log ++ y.log)) (y.answer j)))
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hε))

end
end SFM.Repair
