module

public import SFM.RepairLaunch
public import SFM.InformationCostLargePool

/-!
# Numeric bounds on one absolute-price calibration

Signals in the binary policy include the choices at individual ground
labels. Their count can depend linearly on the carrier size. In
contrast, the count of paid oracle calls has only logarithmic factors.
-/

@[expose] public section
namespace SFM.Repair.Limits

open Finset InformationCost PriceTransport MeasuredSample MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

variable {n a b d e x y k R L m : ℕ} {α Z : Type} [Fintype α] [Fintype Z]

def Bound (n x d : ℕ) := x ≤ overhead n ^ d

namespace Bound

theorem c (n : ℕ) {x : ℕ} (hx : x ≤ 1048576) : Bound n x 1 := by
  rw [Bound,pow_one]; exact hx.trans (overhead_min n)

theorem one (n : ℕ) : Bound n 1 1 := c n (by decide)
theorem two (n : ℕ) : Bound n 2 1 := c n (by decide)
theorem four (n : ℕ) : Bound n 4 1 := c n (by decide)
theorem eight (n : ℕ) : Bound n 8 1 := c n (by decide)
theorem first (h : x ≤ overhead n) : Bound n x 1 := by rw [Bound,pow_one]; exact h

theorem up (hx : Bound n x d) (he : d ≤ e) : Bound n x e :=
  le_trans hx (Nat.pow_le_pow_right (overhead_one n) he)

theorem mul (hx : Bound n x d) (hy : Bound n y e) : Bound n (x*y) (d+e) :=
  (Nat.mul_le_mul hx hy).trans_eq (pow_add _ _ _).symm

theorem square (hx : Bound n x d) : Bound n (x^2) (d+d) := by
  rw [sq]; exact hx.mul hx

theorem add (hx : Bound n x d) (hy : Bound n y e) : Bound n (x+y) (max d e + 1) := by
  rw [Bound,pow_succ]
  refine (Nat.add_le_add (hx.up (le_max_left d e)) (hy.up (le_max_right d e))).trans ?_
  rw [← mul_two]
  exact Nat.mul_le_mul_left _ ((show 2 ≤ 2^20 by decide).trans (overhead_min n))

theorem le (hx : Bound n x d) (he : d ≤ e) : x ≤ overhead n ^ e := hx.up he

end Bound

open _root_.SFM.Repair.Limits.Bound

theorem groups (hz : Fintype.card Z ≤ overhead n ^ 32) :
    Bound n (Rows.cardinal Z) 34 :=
  (((show Bound n (Fintype.card Z) 32 from hz).mul (eight n)).add (one n)).up (by decide)

theorem setup (hz : Fintype.card Z ≤ overhead n ^ 32)
    (hl : L ≤ overhead n) (hr : R ≤ overhead n) (hk : k ≤ overhead n) :
    maxSetup L R k (Rows.cardinal Z) ≤ overhead n ^ 64 := by
  have h₁ := ((two n).mul (first hk)).add (one n)
  have h₂ := ((c n (x := 2048) (by decide)).mul (first hl).square).add ((first hr).mul (Bound.four n))
  have h₃ := (h₁.mul h₂).add (one n)
  have h₄ := ((Bound.four n).mul (first hl)).add (one n)
  exact ((groups hz).mul (h₃.add h₄)).le (by decide)

private theorem factor_bits (m L R k : ℕ) :
    calibBits m L R k ≤ (m+1) * calibBits 1 L R k := by
  unfold calibBits
  ring_nf
  omega

theorem setup_bits (hz : Fintype.card Z ≤ overhead n ^ 32)
    (hl : L ≤ overhead n) (hr : R ≤ overhead n) (hk : k ≤ overhead n) (m : ℕ) :
    maxSetupBits m L R k (Rows.cardinal Z) ≤ (m+1) * overhead n ^ 64 := by
  have h₁ := ((two n).mul (first hk)).add (one n)
  have h₂ := ((c n (x := 7) (by decide)).add (first hl)).add (first hl)
  have h₃ := ((c n (x := 0) (by decide)).add h₂).add ((one n).mul h₂)
  have h₄ := (first hl).mul (((c n (x := 1024) (by decide)).mul (first hl)).mul h₃)
  have h₅ := (first hr).mul ((c n (x := 0) (by decide)).add (one n))
  have h₆ := h₁.mul (h₄.add h₅)
  unfold maxSetupBits
  refine (Nat.mul_le_mul_left _ (factor_bits m L R k)).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (((groups hz).mul h₆).le (by decide))

theorem parameters (n : ℕ) : Sparse.levels (2*n) ≤ overhead n ∧
    16 ≤ overhead n ∧ 305 * Sparse.levels (2*n) ≤ overhead n :=
  ⟨Nat.le_mul_of_pos_left _ (by decide : 0 < 2^20),
    (show 16 ≤ 2^20 by decide).trans (overhead_min n),
    Nat.mul_le_mul_right _ (by decide : 305 ≤ 2^20)⟩

end
end SFM.Repair.Limits
