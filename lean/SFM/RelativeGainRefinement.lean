module
public import SFM.RelativeGain

/-!
# Information monotonicity for candidate observations

Recording more of a test can only increase its expected gain. This
accounts for both the hidden words and the ordinary means in the Huber
term. In particular a bound proved with a public random setting remains
valid after discarding part of the transcript.
-/

@[expose] public section
namespace SFM.RelativeGain
open Finset Resample Movement
open scoped Classical
noncomputable section

variable {Ω T Y A U L : Type*} {Z : U → Type*} [Fintype Ω] (μ : Law Ω)
  (t : Ω → T) (u : Ω → Y) (hu : ∀ x y, u x = u y → t x = t y)

include hu

theorem mean_entropy_le [Fintype A] (r : Ω → A) :
    avg μ (fun a => entropy r (kernel μ u a)) ≤
      avg μ (fun a => entropy r (kernel μ t a)) := by
  rw [← sub_nonneg, ← Information.mean_gain μ t u r hu]
  rw [← avg_const μ 0]
  apply avg_mono
  intro a ha
  apply RecordEntropy.charge_nonneg r (kernel_nonneg μ t a) (kernel_nonneg μ u a)
  intro x hx
  by_cases he : u x = u a
  · rw [kernel, ite_eq_left (hu x a he)] at hx
    have hzero : μ.p x = 0 := (div_eq_zero_iff.mp hx).resolve_right (mass_pos μ t ha).ne'
    simp [kernel, hzero]
  · simp [kernel, he]

theorem mean_huber_le {b : ℝ} (hb : 0 < b) (F : Ω → ℝ) :
    avg μ (fun a => huber b (posterior μ t F a)) ≤
      avg μ (fun a => huber b (posterior μ u F a)) := by
  rw [← sub_nonneg, ← StoppedHuber.mean_error μ t u F (huber b) (slope b) hu]
  exact avg_nonneg μ fun a => excess_nonneg hb _ _

theorem mean_huberSum_le [Fintype L] (X : L → Ω → Bool) {b : ℝ} (hb : 0 < b) :
    avg μ (fun a => huberSum b (means X (kernel μ t a))) ≤
      avg μ (fun a => huberSum b (means X (kernel μ u a))) := by
  simp only [huberSum, avg_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h (f : Ω → ℝ) (i : L) : means X f i =
      ∑ x, f x * flag (fun y => X i y = true) x := rfl
  simpa only [posterior, mul_sub, sum_sub_distrib, h] using mean_huber_le μ t u hu hb
    (fun x => flag (fun y => X i y = true) x - flag (fun y => X j y = true) x)

theorem decrease_le [Fintype L] [Fintype U] [∀ l, Fintype (Z l)]
    (X : L → Ω → Bool) (R : Records Ω U Z) {b n : ℝ} (hb : 0 < b) (hn : 0 < n) :
    decrease μ t X R b n ≤ decrease μ u X R b n := by
  apply sub_le_sub_left
  simp only [energy, avg_sub, avg_div, potential, avg_sum]
  refine sub_le_sub ?_ (div_le_div_of_nonneg_right (mean_huberSum_le μ t u hu X hb) hn.le)
  exact sum_le_sum fun l _ => div_le_div_of_nonneg_right
    (mean_entropy_le μ t u hu (R.record l)) (R.positive l).le

end
end SFM.RelativeGain
