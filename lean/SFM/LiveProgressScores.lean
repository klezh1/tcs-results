module

public import SFM.LiveProgressBoostSeparation

/-!
# The signed list of scores for the absolute sampler

Both signs are present. At least one sign preserves every witnessed
separation even if the other sign causes a cancellation. Including
the center itself gives a list of odd cardinality, also for an empty
coordinate type.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset
noncomputable section

variable {Z ι : Type*} (z : Z → ι → ℝ) (q : ι → ℝ)

def score : Option (Bool × Z) → ι → ℝ
  | none => q
  | some (true, k) => q + z k
  | some (false, k) => q - z k

namespace score
variable {z q} {D : ι → ι → ℝ} {C L : ℝ}

theorem range (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hz : ∀ k i, |z k i| ≤ 1)
    (a : Option (Bool × Z)) (i : ι) :
    -2 ≤ score z q a i ∧ score z q a i ≤ 2 := by
  rcases a with _ | ⟨b, k⟩
  · change -2 ≤ q i ∧ q i ≤ 2
    constructor <;> linarith only [hq i]
  obtain ⟨ha, hb⟩ := abs_le.mp (hz k i)
  cases b <;> simp only [score, Pi.add_apply, Pi.sub_apply] <;>
    constructor <;> linarith only [ha, hb, hq i]

theorem separates (q : ι → ℝ) (hc : 0 ≤ C)
    (hz : ∀ i j, ∃ k, D i j ≤ C * |z k i - z k j|) (i j : ι) :
    ∃ a, D i j ≤ C * |score z q a i - score z q a j| := by
  obtain ⟨k, hk⟩ := hz i j
  let x := score z q (some (true, k)) i - score z q (some (true, k)) j
  let y := score z q (some (false, k)) i - score z q (some (false, k)) j
  have he : x - y = 2 * (z k i - z k j) := by
    simp only [x, y, score, Pi.add_apply, Pi.sub_apply]
    ring
  have hh := abs_sub x y
  rw [he, abs_mul, abs_of_pos two_pos] at hh
  rcases le_total |x| |y| with h | h
  · exact ⟨some (false, k), hk.trans (mul_le_mul_of_nonneg_left
      (show |z k i - z k j| ≤ |y| by linarith only [hh, h]) hc)⟩
  · exact ⟨some (true, k), hk.trans (mul_le_mul_of_nonneg_left
      (show |z k i - z k j| ≤ |x| by linarith only [hh, h]) hc)⟩

theorem lip (hL : 0 ≤ L) (hd : ∀ i j, 0 ≤ D i j)
    (hq : ∀ i j, |q i - q j| ≤ 16 * D i j)
    (hz : ∀ k i j, |z k i - z k j| ≤ L * D i j)
    (a : Option (Bool × Z)) (i j : ι) :
    |score z q a i - score z q a j| ≤ (L + 16) * D i j := by
  rw [add_mul, add_comm (L * _)]
  rcases a with _ | ⟨b, k⟩
  · exact (hq i j).trans (le_add_of_nonneg_right (mul_nonneg hL (hd i j)))
  cases b
  · simp only [score, Pi.sub_apply]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (hq i j) (hz k i j))
  · simp only [score, Pi.add_apply]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hq i j) (hz k i j))

end score
end
end SFM.LiveProgress
