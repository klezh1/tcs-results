module

public import SFM.FrozenBankProxy

/-!
# Capacity for the segments cut by sparse marks
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset FiniteMenu InformationCost
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B]
    [Fintype Z] [Nonempty Z] {R : Scene α ι B Z}
    {n k : ℕ} {s : Budget.Scale} {G : Global n}

theorem proxy_length_marks (h : Large s n) (hg : G.Sized)
    (hz : Fintype.card Z ≤ InformationCost.pool n) (hu : R.h / R.u ≤ s.p 65)
    (hc : k ≤ n) : 2*(R.keys.length + (2*k+1)*R.keys.length) ≤ G.bound := by
  have hk : R.keys.length ≤ n := Nat.cast_le.mp ((h.reserve_price.keys R hz hu).trans
    ((s.mono (show (67:ℤ) ≤ 32000000 by decide)).trans_eq (s.unit.trans h.actual)))
  have hn : 8 ≤ n := (by decide : 8 ≤ 32).trans h.hn
  have hn' : R.keys.length ≤ n * n := hk.trans (Nat.le_mul_of_pos_right n (by omega))
  calc
    _ ≤ 2*(n*n + (3*n)*n) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hn' (Nat.mul_le_mul (by omega) hk))
    _ = 8 * n^2 := by ring
    _ ≤ n * n^2 := Nat.mul_le_mul_right _ hn
    _ = n^3 := (pow_succ' n 2).symm
    _ ≤ G.bound := hg.finite_power (by decide) (by omega)

end
end SFM.BaseField.Scene

