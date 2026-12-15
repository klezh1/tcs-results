module

public import SFM.PriceTransportTravel

/-!
# The active mass estimate by a single dual test

Average the signed group prices' test functions under the phase law.
Before averaging they may have large jumps. Two labels see different
test values only when their representatives differ, and a label can
contribute only at scales below its dummy radius. These two facts
make the average a bounded-slope transport test. No primal flow or
duality theorem is required.
-/

@[expose] public section
namespace SFM.PriceTransport.Travel
open Finset Slab SlabSlack Transport
open scoped Classical
noncomputable section

variable {ι Ω : Type*}

/-- The augmented distance when the dummy radii are 1-Lipschitz. -/
def cost (D : ι → ι → ℝ) (ρ : ι → ℝ) : Option ι → Option ι → ℝ
  | none, none => 0
  | some i, none => ρ i
  | none, some i => ρ i
  | some i, some j => min (D i j) (ρ i + ρ j)

variable {ρ : ι → ℝ} {D : ι → ι → ℝ}

theorem cost_nonneg (hd : ∀ i j, 0 ≤ D i j) (hr : ∀ i, 0 ≤ ρ i) (i j : Option ι) :
    0 ≤ cost D ρ i j := by
  cases i <;> cases j
  · exact le_rfl
  · exact hr _
  · exact hr _
  · exact le_min (hd _ _) (add_nonneg (hr _) (hr _))

theorem augment_lip {b : ι → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ i, |b i| ≤ a * ρ i)
    (hl : ∀ i j, |b i - b j| ≤ a * D i j) (i j : Option ι) :
    |augment b i - augment b j| ≤ a * cost D ρ i j := by
  cases i with
  | none => cases j with
    | none => simp [augment,cost]
    | some j => simpa [augment,cost] using hb j
  | some i => cases j with
    | none => simpa [augment,cost] using hb i
    | some j =>
      rw [augment, augment, cost, mul_min_of_nonneg _ _ ha]
      exact le_min (hl i j) ((abs_sub _ _).trans
        ((add_le_add (hb i) (hb j)).trans_eq (mul_add _ _ _).symm))

variable [Fintype ι] [DecidableEq ι] (μ : SlabSlack.Law Ω) (r : Ω → ι → Option ι)
  (g : ι → ℝ) (s : ℝ)

def test (i : ι) := μ.mean (fun a => s * charge (r a) g i)

theorem dot : ∑ i, augment (test μ r g s) i * balanced g i =
    s * μ.mean (fun a => mass (r a) g) := by
  rw [Fintype.sum_option]
  simp only [augment, balanced, zero_mul, zero_add, test, Law.mean, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← charge_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem abs_mean (f : Ω → ℝ) : |μ.mean f| ≤ μ.mean (fun a => |f a|) := by
  unfold Law.mean
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl ?_))
  intro a ha
  rw [abs_mul, abs_of_nonneg (μ.nonneg a ha)]

variable {s} (hs : 0 ≤ s)

include hs in
theorem test_abs (hr : ∀ i, 0 ≤ ρ i)
    (ha : ∀ a ∈ μ.support, ∀ i, r a i ≠ none → s ≤ ρ i)
    (i : ι) : |test μ r g s i| ≤ ρ i := by
  refine (abs_mean μ _).trans ?_
  refine (μ.mono (g := fun _ => ρ i) ?_).trans_eq (μ.mean_const _)
  intro a h
  by_cases he : r a i = none
  · simpa [charge, he, augment] using hr i
  · rw [abs_mul, abs_of_nonneg hs]
    exact (mul_le_of_le_one_right hs (charge_abs (r a) g i)).trans (ha a h i he)

omit [Fintype ι] in
def hit (i j : ι) (a : Ω) : ℝ := if r a i = r a j then 0 else 1

include hs in
theorem test_diff (i j : ι) : |test μ r g s i - test μ r g s j| ≤
    2 * (s * μ.mean (hit r i j)) := by
  have he : test μ r g s i - test μ r g s j =
      μ.mean (fun a => s * (charge (r a) g i - charge (r a) g j)) := by
    simp only [test, Law.mean, mul_sub, sum_sub_distrib]
  rw [he, ← μ.mean_mul, ← μ.mean_mul]
  refine (abs_mean μ _).trans (μ.mono ?_)
  intro a _
  rw [abs_mul, abs_of_nonneg hs, hit]
  split
  · next he => simp [charge, he]
  · have h : |charge (r a) g i - charge (r a) g j| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (charge_abs _ _ _) (charge_abs _ _ _)).trans
        (by norm_num))
    exact (mul_le_mul_of_nonneg_left h hs).trans_eq (by ring)

include hs in
theorem dual (hd : ∀ i j, 0 ≤ D i j) (hr : ∀ i, 0 ≤ ρ i)
    (ha : ∀ a ∈ μ.support, ∀ i, r a i ≠ none → s ≤ ρ i)
    {L : ℝ} (hL : 0 ≤ L) (hc : ∀ i j, s * μ.mean (hit r i j) ≤ L * D i j) :
    s * μ.mean (fun a => mass (r a) g) ≤
      (2*L+1) * W (cost D ρ) (balanced g) := by
  rw [← dot]
  have hp : (1 : ℝ) ≤ 2*L+1 := by linarith
  refine dot_le_mul_W (cost_nonneg hd hr) (balanced_total _)
    (zero_le_one.trans hp) (augment_lip (zero_le_one.trans hp) ?_ ?_)
  · exact fun i => (test_abs μ r g hs hr ha i).trans (le_mul_of_one_le_left (hr i) hp)
  · intro i j
    refine (test_diff μ r g hs i j).trans ?_
    rw [add_mul, one_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hc i j) two_pos.le).trans
      (le_add_of_nonneg_right (hd i j))

end
end SFM.PriceTransport.Travel
