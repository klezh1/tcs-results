module

public import SFM.MeasuredSampleRatio

/-!
# Compiling a choice with measured weights

Each branch is a valid policy with the same query budget. The
branches may themselves adapt to future measurements. The choice
uses ratio signals only, and a separate fallback policy implements
the degenerate case of all weights vanishing.
-/

@[expose] public section
namespace SFM.PriceTransport.Choice
open Finset MeasuredSample SampleGrid.Program
open scoped Classical
noncomputable section

variable {α β J : Type} {h : History α} [Fintype α]
  {w : J → Table α → ℝ} {S : Finset J}

theorem measured_sum (hm : ∀ j ∈ S, Measured h (w j)) :
    Measured h (fun f => ∑ j ∈ S, w j f) := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using Measured.zero h
  | @insert j S hj ih =>
    simp only [sum_insert hj]
    exact (hm _ (mem_insert_self _ _)).add
      (ih (fun i hi => hm i (mem_insert_of_mem hi)))

omit [Fintype α] in
def select (S : Finset J) (w : J → Table α → ℝ) (v : J → Goal α β) (fallback : Goal α β) :
    Goal α β := fun f g =>
  if (∑ j ∈ S, w j f) = 0 then fallback f g
  else (∑ j ∈ S, w j f * v j f g) / (∑ j ∈ S, w j f)

variable {v : J → Goal α β} {fallback : Goal α β}

omit [Fintype α] in
theorem scaled (f : Table α) (g : β → ℝ) (hn : ∀ j ∈ S, 0 ≤ w j f) :
    (∑ j ∈ S, w j f) * select S w v fallback f g =
      ∑ j ∈ S, w j f * v j f g := by
  unfold select
  split
  · next he =>
    rw [he, zero_mul]
    exact (sum_eq_zero (fun j hj => by
      rw [(sum_eq_zero_iff_of_nonneg hn).mp he j hj, zero_mul])).symm
  · next he => exact mul_div_cancel₀ _ he

omit [Fintype α] in
theorem insert_eq {j : J} (hj : j ∉ S) (f : Table α) (g : β → ℝ)
    (hn : ∀ i ∈ insert j S, 0 ≤ w i f) :
    fraction (w j f) (∑ i ∈ insert j S, w i f) * v j f g +
      (1 - fraction (w j f) (∑ i ∈ insert j S, w i f)) * select S w v fallback f g =
      select (insert j S) w v fallback f g := by
  have hj' := hn j (mem_insert_self _ _)
  have hs : ∀ i ∈ S, 0 ≤ w i f := fun i hi => hn i (mem_insert_of_mem hi)
  have hsum := sum_nonneg hs
  by_cases hz : (∑ i ∈ insert j S, w i f) = 0
  · have hjz := (sum_eq_zero_iff_of_nonneg hn).mp hz j (mem_insert_self _ _)
    have hsz : ∑ i ∈ S, w i f = 0 := by
      simpa only [sum_insert hj, hjz, zero_add] using hz
    simp only [select, hz, hsz, ↓reduceIte, fraction]
    simp
  · have hp : (∑ i ∈ insert j S, w i f) *
        fraction (w j f) (∑ i ∈ insert j S, w i f) = w j f :=
      mass_mul_fraction hj' (by rw [sum_insert hj]; exact le_add_of_nonneg_right hsum)
    have hq : (∑ i ∈ insert j S, w i f) * (1 - fraction (w j f) (∑ i ∈ insert j S, w i f)) =
        ∑ i ∈ S, w i f := by
      rw [mul_sub, mul_one, hp, sum_insert hj, add_sub_cancel_left]
    apply mul_left_cancel₀ hz
    rw [mul_add, ← mul_assoc, hp, ← mul_assoc, hq, scaled f g hs, scaled f g hn, sum_insert hj]

variable [DecidableEq α] {D : Decoder α β} {q : ℕ}

theorem compile (hm : ∀ j ∈ S, Measured h (w j))
    (hn : ∀ f, IsSubmodular f → ∀ j ∈ S, 0 ≤ w j f)
    (hv : ∀ j ∈ S, Compiles h q D (v j)) (hz : Compiles h q D fallback) :
    Compiles h q D (select S w v fallback) := by
  induction S using Finset.induction_on with
  | empty => exact hz.congr fun _ _ _ => by simp [select]
  | @insert j S hj ih =>
    have hb := ih (fun i hi => hm i (mem_insert_of_mem hi))
      (fun f hf i hi => hn f hf i (mem_insert_of_mem hi))
      (fun i hi => hv i (mem_insert_of_mem hi))
    exact (Compiles.ratio (hm j (mem_insert_self _ _)) (measured_sum hm)
      (hv j (mem_insert_self _ _)) hb).congr fun f hf g => insert_eq hj f g (hn f hf)

end
end SFM.PriceTransport.Choice
