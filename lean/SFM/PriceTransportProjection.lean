module

public import SFM.PriceTransportMarks
public import SFM.PriceTransportTravel
public import SFM.MeasuredSamplePost

/-!
# Sending signed marks to active representatives

Inactive marks become the zero output. Active marks keep their sign.
The resulting expectation is the sum over the entire original fibre,
and the operation cannot increase total absolute bias.
-/

@[expose] public section
namespace SFM.PriceTransport.Marks
open Finset MeasuredSample Bucket Travel
open scoped Classical
noncomputable section

variable {α ι I : Type} (r : ι → Option I) (v : Goal α (Bucket.Mark ι))

def send : Bucket.Mark ι → Bucket.Mark I
  | none => none
  | some (i,b) => (r i).map (fun k => (k,b))

def project : Goal α (Bucket.Mark I) := fun f g => v f (fun z => g (send r z))

theorem project_paid [Fintype α] [DecidableEq α] {h : History α} {q : ℕ}
    (hv : Compiles h q (discrete α (Bucket.Mark ι)) v) :
    Compiles h q (discrete α (Bucket.Mark I)) (project r v) := hv.map _

variable [Fintype ι] [DecidableEq ι] [DecidableEq I] {f : Table α}

theorem send_value (M : ℝ) (a : I) (z : Bucket.Mark ι) :
    Bucket.value M a (send r z) =
      ∑ i, if r i = some a then Bucket.value M i z else 0 := by
  cases z with
  | none => simp [Bucket.value,send]
  | some z =>
    obtain ⟨i,b⟩ := z
    rw [sum_eq_single i]
    · cases he : r i <;> simp [Bucket.value,send,he]
    · exact fun j _ hj => by simp [Bucket.value,Ne.symm hj]
    · simp

theorem project_moment (hv : Realized v f) (M : ℝ) (a : I) :
    project r v f (Bucket.value M a) =
      ∑ i, if r i = some a then v f (Bucket.value M i) else 0 := by
  unfold project
  rw [← hv.law]
  simp_rw [send_value,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : r i = some a
  · simp only [h, ↓reduceIte]
    exact hv.law _
  · simp [h]

theorem project_error [Fintype I] (hv : Realized v f) (M : ℝ) (y : ι → ℝ) :
    (∑ a, |(∑ i, if r i = some a then y i else 0) - project r v f (Bucket.value M a)|) ≤
      ∑ i, |y i - v f (Bucket.value M i)| := by
  simp_rw [project_moment r v hv, ← sum_sub_distrib]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  cases hi : r i with
  | none => simp
  | some j =>
    rw [sum_eq_single j]
    · simp
    · exact fun k _ hk => by simp [Ne.symm hk]
    · simp

theorem active_moment (p : ι → Option ι) (hv : Realized v f) (M : ℝ) (a : ι) :
    project p v f (Bucket.value M a) = group p (fun i => v f (Bucket.value M i)) a :=
  project_moment p v hv M a

end
end SFM.PriceTransport.Marks
