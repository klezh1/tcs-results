module

public import SFM.PriceTransportRealized

/-!
# Combining calibrated signed endpoint laws

Only a single sample is needed, even for a long sum of signed
estimators. The rescaled discrete output uses the sum of the caps
as its one common magnitude. The exact moment identity also covers
zero caps and an empty family.
-/

@[expose] public section
namespace SFM.PriceTransport.Marks
open Finset MeasuredSample Bucket
open scoped Classical
noncomputable section

variable {α ι J : Type} (S : Finset J) (M : J → Table α → ℝ)
    (v : J → Goal α (Bucket.Mark ι))

def total (f : Table α) := ∑ j ∈ S, M j f

def mix : Goal α (Bucket.Mark ι) :=
  Choice.select S M v (fun _ g => g none)

variable {S M v} {f : Table α} {h : History α} {q : ℕ}

theorem nonneg (hn : ∀ j ∈ S, 0 ≤ M j f) : 0 ≤ total S M f := sum_nonneg hn

theorem measured [Fintype α] (hm : ∀ j ∈ S, Measured h (M j)) :
    Measured h (total S M) := Choice.measured_sum hm

theorem compile [Fintype α] [DecidableEq α] (hm : ∀ j ∈ S, Measured h (M j))
    (hn : ∀ f, IsSubmodular f → ∀ j ∈ S, 0 ≤ M j f)
    (hv : ∀ j ∈ S, Compiles h q (discrete α (Bucket.Mark ι)) (v j)) :
    Compiles h q (discrete α (Bucket.Mark ι)) (mix S M v) :=
  Choice.compile hm hn hv (Compiles.fixed _ _ _)

variable [Fintype ι] [DecidableEq ι]

theorem moment (hn : ∀ j ∈ S, 0 ≤ M j f) (hv : ∀ j ∈ S, Realized (v j) f)
    (hm : Realized (mix S M v) f) (i : ι) :
    mix S M v f (Bucket.value (total S M f) i) =
      ∑ j ∈ S, v j f (Bucket.value (M j f) i) := by
  rw [CountMotion.value_eq, hm.scale]
  refine (Choice.scaled f (CountMotion.eval i) (v := v)
    (fallback := fun _ g => g none) hn).trans ?_
  refine sum_congr rfl fun j hj => ?_
  rw [CountMotion.value_eq, (hv j hj).scale]

theorem error (hn : ∀ j ∈ S, 0 ≤ M j f) (hv : ∀ j ∈ S, Realized (v j) f)
    (hm : Realized (mix S M v) f) (y : J → ι → ℝ) (e : J → ℝ)
    (he : ∀ j ∈ S, (∑ i, |y j i - v j f (Bucket.value (M j f) i)|) ≤ e j) :
    (∑ i, |(∑ j ∈ S, y j i) - mix S M v f (Bucket.value (total S M f) i)|) ≤
      ∑ j ∈ S, e j := by
  simp_rw [moment hn hv hm, ← sum_sub_distrib]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  exact sum_le_sum he

theorem relative (hn : ∀ j ∈ S, 0 ≤ M j f) (hv : ∀ j ∈ S, Realized (v j) f)
    (hm : Realized (mix S M v) f) (y : J → ι → ℝ) (ε : ℝ)
    (he : ∀ j ∈ S, (∑ i, |y j i - v j f (Bucket.value (M j f) i)|) ≤ ε * M j f) :
    (∑ i, |(∑ j ∈ S, y j i) - mix S M v f (Bucket.value (total S M f) i)|) ≤
      ε * total S M f := by
  unfold total
  rw [mul_sum]
  exact error hn hv hm y (fun j => ε * M j f) he

end
end SFM.PriceTransport.Marks
