module

public import SFM.RestrictionAuditPrePrior
public import SFM.RestrictionAuditPrePower
public import SFM.PriceTransportRegister

/-!
# An observation menu fixed by the padded size alone

The two terminal heights are maxima over public catalogues, not over
inputs or priors. The activation and radius alphabet used to compute
the signed height is the smaller dictionary stockAt, which is already
fixed before taking that maximum.
-/

@[expose] public section
namespace SFM.FiniteMenu.Global
open Finset Parameters
open scoped Classical
noncomputable section

abbrev Ready {n : ℕ} (M : Global n) := M.Covers (PriceTransport.Register.height n)

def forSize (n : ℕ) : Global n := common n (PriceTransport.Register.height n)

theorem ready (n : ℕ) : (forSize n).Ready :=
  common_covers _ _

variable {n U : ℕ} {M : Global n}

theorem Covers.primary_words (h : M.Covers U) (hn : 0 < n) {r : ℕ} (hr : r ≤ n^50) :
    (n^8)^r ≤ M.letters := by
  have hp : n^8 ≤ (n^64)^(repeats n + 1) :=
    (Nat.pow_le_pow_right hn (by decide : 8 ≤ 64)).trans
      (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  exact (Nat.pow_le_pow_left hp _).trans
    ((Nat.pow_le_pow_right (pow_pos (pow_pos hn _) _) hr).trans
      (h.packet.trans (M.ordinary_letters hn)))

theorem ready_at (D : Padding.Size n) :
    (forSize D.m).Ready ∧
    Listed (forSize D.m).numbers (Sparse.SceneScale.floor D.scale)⁻¹ ∧
    (∀ i : ℤ, -2^64 ≤ i → i ≤ 2^64 → Listed (forSize D.m).numbers (D.scale.p i)) :=
  ⟨ready _,D.floor_inverse (ready _).sized,fun _ => D.stock_fixed (ready _).sized⟩

end
end SFM.FiniteMenu.Global
