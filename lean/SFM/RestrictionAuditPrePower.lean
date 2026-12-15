module

public import SFM.SlabLocalListed
public import SFM.SlabLocalReceipts
public import SFM.SlabLocalPrimary
public import SFM.SparseSceneScale

/-!
# Public scales used by the signed and primary price tests

Padding makes the exact reciprocal of the sparse separation floor a
listed rational. All actual dyadic depths fit even the *initial*
dictionary, before installing any terminal measurement alphabet.
-/

@[expose] public section
namespace SFM.FiniteMenu
open Finset
open scoped Classical
noncomputable section

namespace Padding.Size

variable {n : ℕ} (D : Size n) {M : Global D.m}

theorem floor_inverse (h : M.Sized) :
    Listed M.numbers (Sparse.SceneScale.floor D.scale)⁻¹ := by
  have hx : (D.scale.p (-32000320))⁻¹ = D.scale.p 32000320 := by
    apply mul_left_cancel₀ (D.scale.positive (-32000320)).ne'
    rw [mul_inv_cancel₀ (D.scale.positive _).ne',D.scale.mul,
      show (-32000320 : ℤ) + 32000320 = 0 by decide,D.scale.pzero]
  rw [Sparse.SceneScale.floor,hx]
  exact D.stock_fixed h (by decide) (by decide)

theorem scene_threshold (h : M.Sized) :
    ∃ b, D.scale.p (-32000321) ≤ b ∧ b ≤ Sparse.SceneScale.floor D.scale ∧
      Listed M.numbers b⁻¹ :=
  ⟨_,D.scale.mono (by decide : (-32000321 : ℤ) ≤ -32000320),le_rfl,D.floor_inverse h⟩

end Padding.Size
namespace Global.Sized

variable {n d : ℕ} {s : Budget.Scale} {M : Global n} (h : M.Sized)
include h

theorem primary_depth (hs : s.n = n) (hd : Repair.Dyadic.Good s d) :
    2^(d+3) ≤ M.bound :=
  (FilterMesh.depth_le d).trans ((FilterMesh.ticks_le hs hd).trans
    (h.finite_power (by decide) (Nat.cast_pos (α := ℝ) |>.mp
      (zero_lt_one.trans_le (s.one_le.trans_eq hs)))))

theorem primary_activation {j : ℕ} (hn : 2 ≤ n) (hj : 2^j ≤ n^2) :
    Listed M.numbers (1 / 2 ^ j) := by
  have hh : j ≤ Parameters.ceiling n :=
    (Nat.lt_two_pow_self (n := j)).le.trans (hj.trans
      ((Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 64)).trans
        (by unfold Parameters.ceiling; omega)))
  exact ⟨_,h.dyad hh,by simp [Trial.dyadic]⟩

theorem sparse_activation {j : ℕ} (hn : 2 ≤ n)
    (hj : j ≤ 2 * Nat.clog 2 (n^2) + 3) :
    Listed M.numbers (1 / 2 ^ j) := by
  have hh := (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans (h.receipt_depth hn)
  exact ⟨_,M.fraction (show 1 ≤ M.bound from Nat.succ_pos _) hh,by simp⟩

end Global.Sized
end
end SFM.FiniteMenu
