module

public import SFM.FiniteMenuParcel

/-!
# One bounded invoice for two comparison purchases
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section
open LiveProgress.Reset FiniteMenu
variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u v : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)
variable {h : Large s n} 
namespace Station

theorem initial_budget (hc : f.cache = none) :
    1/2 * s.p 1 * s.p 31999936 ≤ budget π u hu b E f := by
  obtain ⟨z,hz⟩ := f.registers.integer (target π) b u.data.past.time (u.rows hu) E
  rw [budget,Refresh.reserved,ite_eq_left hc,Refresh.fee,hz]
  have hp : 0 ≤ f.registers.price (target π) b u.data.past.time (u.rows hu) E := by
    unfold Registers.price
    split <;> norm_num
  exact le_add_of_nonneg_left (add_nonneg (mul_nonneg (s.nn _) (Nat.cast_nonneg _))
    (mul_nonneg (mul_nonneg (s.nn _) (s.nn _)) hp))

private theorem pair_le {a b c d x : ℝ} (p : a+c ≤ 1/8 * x) (q : b+d ≤ 1/8 * x) :
    a+b+(c+d) ≤ 1/4 * x := by linarith only [p,q]

namespace FrontLaw
variable {R} {l : List (SetAt n)} {r : Reply M.I} (D : R.FrontLaw l r)
  (hf : R.Purchase (front T G C π h) (3/16) l)
  (a c : D.Word hf → R.Parcel)

def joint : D.Bill hf where
  pool w := (a w).pool ++ (c w).pool
  fixed w := (a w).fixed ++ (c w).fixed
  fits w := ((a w).fits.joint (c w).fits h.actual
    (a w).steps (c w).steps (a w).cost (c w).cost).1
  size w := ((a w).fits.joint (c w).fits h.actual
    (a w).steps (c w).steps (a w).cost (c w).cost).2.1
  price w := by
    by_cases hc : f.cache = none
    · have hq := ((a w).fits.joint (c w).fits h.actual
        (a w).steps (c w).steps (a w).cost (c w).cost).2.2
      exact (Schedule.initial_price hq (a w).bound (c w).bound).trans
        (mul_le_mul (by norm_num) (initial_budget hc)
          (mul_nonneg (mul_nonneg (by norm_num) (s.nn _)) (s.nn _)) (by norm_num))
    erw [List.length_append,Schedule.cost_append,Nat.cast_add,Nat.cast_add]
    exact pair_le ((a w).price hc) ((c w).price hc)

end FrontLaw
end Station
end
end SFM.Prior.Control
