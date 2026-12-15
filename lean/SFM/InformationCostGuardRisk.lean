module
public import SFM.InformationCostGuardLaw
public import SFM.RelativeGainGuard

/-!
# Alarm bound for the physical sampler

Only rows in the current support need satisfy the failure bound.
-/

@[expose] public section
namespace SFM.InformationCost.Guarded
open Finset Kernels Prior PolicyTrace MeasuredSample MeasuredSample.Run
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y Z ι D : Type} {S : List Q → Type}
    [Fintype ι] (B : Type) [Fintype B] (y : Y) (ok : ι → Z → Prop)
    (P : Problem Ω Code Q A R Y S) (x : ι → Ω)
    {σ : Type} (u : State ι Q σ) (hu : u.positive)
    {q a : ℕ} (p : Policy Q R Z S u.paid q a) (save : Z → D)

local notation "M₀" => (motor B y ok P x)
local notation "a₀" => (start p (State.weight u))
local notation "T₀" => (withAnswer P (fun _ (_ : Z) => True))
local notation "p₀" => (plan B y ok P x p (State.weight u) save)

open Movement

theorem rejection [Fintype R] {δ : ℝ}
    (hfail : ∀ i, 0 < u.weight i →
      (trial T₀ (x i) p).mean (fun z => if ok i z.answer then 0 else 1) ≤ δ) :
    RelativeGain.Guard.rejection P x p₀ (repack u none) hu ≤ δ := by
  let ν := u.rows hu
  have total : ∑ i, ν.p i * δ = δ := by rw [← sum_mul,ν.total,one_mul]
  refine le_trans ?_ total.le
  have flip (r : Prop) : @ite ℝ (¬r) (Classical.propDecidable _) 1 0 =
      (if r then 0 else 1) := by by_cases he : r <;> simp [he]
  unfold RelativeGain.Guard.rejection prob
  simp only [trialLaw,Point,Fintype.sum_prod_type,flag,flip,mul_assoc,← mul_sum]
  simp only [plan,Plan.universal_passes,Plan.universal_likelihood]
  refine sum_le_sum fun i _ => ?_
  change ν.p i * (∑ v : Word R B (q+a+1),
    risk B y ok P x p u.weight i (List.ofFn v)) ≤ ν.p i * δ
  rcases (ν.nonneg i).eq_or_lt with h0|hi
  · simp only [←h0,zero_mul,le_refl]
  have h := (u.support hu i).mp hi
  rw [row_risk B y ok P x p u.weight i hu.1 h]
  exact mul_le_mul_of_nonneg_left (hfail i h) hi.le

end
end SFM.InformationCost.Guarded
