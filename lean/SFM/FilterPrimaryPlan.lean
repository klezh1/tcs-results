module
public import SFM.FilterPrimaryControl
public import SFM.FrozenBankBill

/-!
# The refresh rule and its actual charge

The first measurement stores every active cell. A later reset stores
only the cells intersecting charged position traces. At a visit with
no reset the primary cost is zero, even if some sparse strips change.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section
open LiveProgress.Reset LiveProgress.Reset.Projection
variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)
  {h : Large s n} (hist : f.PrimaryHistory h π M u b E)

local notation "reset₀" => f.registers.reset (target π) b u.data.past.time (u.rows hu) E
local notation "A₀" => f.registers.visit u.data.past.time (u.rows hu) E

theorem primary_allowance (hr : reset₀) (hc : f.cache ≠ none) :
    s.p 150 * s.p 19100000 ≤ (1/8:ℝ) * budget π u hu b E f := by
  obtain ⟨z,hz⟩ := f.registers.integer (target π) b u.data.past.time (u.rows hu) E
  rw [budget,Refresh.reserved,ite_eq_right hc,add_zero,Refresh.fee,hz,Registers.price,
    ite_eq_left hr,mul_one,s.mul,s.mul]
  have hp := s.step_le (show (150:ℤ) + 19100000 < 1 + 24277718 by decide)
  have hz' : 0 ≤ s.p 1 * (z:ℝ) := mul_nonneg (s.nn _) (Nat.cast_nonneg _)
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by norm_num : (0:ℝ) < 8),mul_comm]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 32) (s.nn _)).trans
    (hp.trans (le_add_of_nonneg_left hz'))

namespace FrontLaw
variable {R} {l : List (SetAt n)} {r : Reply M.I} (D : R.FrontLaw l r)
    (hf : R.Purchase (front T G C π h) (3/16) l)

include hist in
theorem primary_plan : Nonempty (D.PrimaryPlan hf) := by
  by_cases hc : f.cache = none
  · exact ⟨⟨fun _ => True,fun hn => (hn hc).elim,fun _ he => (he trivial).elim⟩⟩
  by_cases hr : reset₀
  · refine ⟨⟨fun a => dirty R.picture.projection a.val,?_,
      fun a ha => R.primary_clean hist hc a.val ha⟩⟩
    intro _
    have hw := dirty_weight R.picture.projection (R.design h) (D.values hf) R.picture.count
    exact (mul_le_mul_of_nonneg_left hw (s.nn _)).trans (primary_allowance hr hc)
  · refine ⟨⟨fun _ => False,?_,fun a _ => R.primary_quiet hist hr a.val⟩⟩
    intro _
    simp only [Design.Pilots.weight,filter_false,sum_empty,mul_zero]
    exact mul_nonneg (by norm_num) (budget_nonneg _ _ _ _ _ _)

end FrontLaw
end
end SFM.Prior.Control.Station
