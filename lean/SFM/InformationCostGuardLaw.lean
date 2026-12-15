module
public import SFM.InformationCostGuardAct

/-!
# Exact failure law of the guarded policy

Conditioning on the row and summing out its one admissible check
letter gives exactly the failure probability of the physical sampler.
-/

@[expose] public section
namespace SFM.InformationCost.Guarded
open Finset Kernels Prior PolicyTrace MeasuredSample MeasuredSample.Run
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y Z ι D : Type} {S : List Q → Type}
    [Fintype ι] (B : Type) [Fintype B] (y : Y) (ok : ι → Z → Prop)
    (P : Problem Ω Code Q A R Y S) (x : ι → Ω)
    {h : List Q} {q a : ℕ} (p : Policy Q R Z S h q a) (w : ι → ℝ)

local notation "F₀" => (control B y ok Q R S)
local notation "M₀" => (motor B y ok P x)
local notation "a₀" => (start p w)
local notation "T₀" => (withAnswer P (fun _ (_ : Z) => True))

variable (i : ι) (l : List (Letter R B))
local notation "v₀" => (Machine.finish M₀ a₀ h l)


def risk : ℝ :=
  (M₀).likelihood P x a₀ h i l * (if (M₀).passes a₀ h l then 0 else 1)

variable [Fintype R]

theorem sum_at (hw : ∀ j, 0 ≤ w j) (hi : 0 < w i) (hl : l.length = q+a) :
    ∑ e : Letter R B, risk B y ok P x p w i (l ++ [e]) =
      (M₀).likelihood P x a₀ h i l * (if accepts ok (v₀).1.data i then 0 else 1) := by
  rcases ((M₀).likelihood_nonneg P x a₀ h i l).eq_or_lt with h0|hL
  · simp only [risk,Machine.likelihood_append, ←h0, zero_mul, sum_const_zero]
  have hp := decoded B y ok P x p w i l hw hi hl hL
  let e : Letter R B := .inr (.inl (decide (accepts ok (v₀).1.data i)))
  rw [sum_eq_single e]
  · have he : 0 < (M₀).likelihood P x a₀ h i (l ++ [e]) := by
      rw [letter_prob B y ok P x p w i l hp]
      simpa [e] using hL
    rw [risk, passes_iff B y ok P x p w i l hp e he, letter_prob B y ok P x p w i l hp]
    simp [e]
  · intro b _ hb
    rw [risk, letter_prob B y ok P x p w i l hp b, ite_eq_right (Ne.symm hb),mul_zero,zero_mul]
  · simp

theorem row_risk (hw : ∀ j, 0 ≤ w j) (hi : 0 < w i) :
    ∑ v : Word R B (q+a+1), risk B y ok P x p w i (List.ofFn v) =
      (trial T₀ (x i) p).mean (fun z => if ok i z.answer then 0 else 1) := by
  rw [sum_last B]
  let stat : Statistic Q R B (Register Q R Z S) :=
    fun _ v _ _ _ => if accepts ok v i then 0 else 1
  refine Eq.trans (b := Run.batch P x F₀ a₀ (q+a) i stat) ?_ ?_
  · exact sum_congr rfl fun v _ => sum_at B y ok P x p w i _ hw hi (List.length_ofFn)
  · refine (Run.Executes.block P x (executes B y ok) (fun _ _ => True) (q+a) [] p (steps_le p) w hw i hi stat).trans ?_
    apply congrArg (trial T₀ (x i) p).mean
    funext z
    simp [terminal,stat,accepts_done]

end
end SFM.InformationCost.Guarded
