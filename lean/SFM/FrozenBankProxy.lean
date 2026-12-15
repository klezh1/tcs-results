module

public import SFM.InformationCostLargePrice
public import SFM.BaseFieldBuild
public import SFM.FiniteMenuStockSize

/-!
# Menu capacity for the sparse proxy readings

The merged invoice needs at most two entries per key and position,
including the initial key blocks.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset FiniteMenu InformationCost
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B]
    [Fintype Z] [Nonempty Z] {R : Scene α ι B Z} {P : Finset α} {l : List ι}
    {n : ℕ} {s : Budget.Scale} {G : Global n}

theorem proxy_length (h : Large s n) (hg : G.Sized) (hs : R.n = n) (hL : R.Segment P l)
    (hz : Fintype.card Z ≤ InformationCost.pool n) (hu : R.h / R.u ≤ s.p 65) :
    2*(R.keys.length + R.positions l * R.keys.length) ≤ G.bound := by
  have hk : R.keys.length ≤ n := Nat.cast_le.mp ((h.reserve_price.keys R hz hu).trans
    ((s.mono (show (67:ℤ) ≤ 32000000 by decide)).trans_eq (s.unit.trans h.actual)))
  have hp : R.positions l ≤ n := (R.positions_le l).trans (hL.size.trans_eq hs)
  have hn : 4 ≤ n := (by decide : 4 ≤ 32).trans h.hn
  have hn' : R.keys.length ≤ n * n :=
    hk.trans (Nat.le_mul_of_pos_right n (by omega))
  calc
    _ ≤ 2*(n*n + n*n) := Nat.mul_le_mul_left _ (Nat.add_le_add hn' (Nat.mul_le_mul hp hk))
    _ = 4 * n^2 := by ring
    _ ≤ n * n^2 := Nat.mul_le_mul_right _ hn
    _ = n^3 := (pow_succ' n 2).symm
    _ ≤ G.bound := hg.finite_power (by decide) (by omega)

end
end SFM.BaseField.Scene

