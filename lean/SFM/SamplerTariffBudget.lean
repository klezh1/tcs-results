module

public import SFM.FiniteMenuParcel
public import SFM.RelativeGainStripUnits

/-!
# Sparse purchases at an ordinary refresh

A changed cell draws on the paid installation count. A band that
persists through a reset draws on the reset charge. These two counts
can be reused for four separate components of the sparse purchase.
All four together use at most one eighth of the posted budget.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section
open BaseField FiniteMenu
variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {u : Desk T G ι C} {hu : u.positive} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}

variable (π u hu b E f)

theorem commonUnits_bound : commonUnits π u hu b E f ≤ s.p 31999750 := by
  refine le_trans ?_ (s.mono (show (24277590:ℤ) ≤ 31999750 by decide))
  apply mul_le_of_le_one_right (s.nn _)
  rw [Registers.price]
  split <;> norm_num

theorem changedUnits_budget :
    s.p 1 * changedUnits π u hu b E f ≤ budget π u hu b E f := by
  have hp : 0 ≤ f.registers.price (target π) b u.data.past.time (u.rows hu) E := by
    rw [Registers.price]
    split <;> norm_num
  rw [budget,changedUnits,commonUnits,mul_add,← mul_assoc,Refresh.fee]
  apply le_add_of_le_of_nonneg
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (s.mono (by decide)) (s.nn 1)) hp)
  · unfold Refresh.reserved
    split
    · exact mul_nonneg (mul_nonneg (by norm_num) (s.nn _)) (s.nn _)
    exact le_rfl

theorem sparse_share (h : Large s n) {w z : ℝ} {j : ℕ} (hj : j ≤ 8191)
    (hw : w ≤ changedUnits π u hu b E f + commonUnits π u hu b E f)
    (hz : z ≤ (overhead n : ℝ)^j * w) :
    z ≤ 1/32 * budget π u hu b E f := by
  have h₁ : (64:ℝ) * (overhead n:ℝ)^j ≤ s.p 1 := by
    have hm : (64:ℝ) ≤ overhead n := by
      exact_mod_cast (show 64 ≤ 2^20 by decide).trans (overhead_min n)
    exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (overhead n:ℝ)^j)).trans
      ((pow_succ' _ j).symm.le.trans (h.cost (j+1) (by omega)))
  have h₂ := mul_le_mul_of_nonneg_right h₁ (changedUnits_nn π u hu b E f)
  have h₃ := hz.trans (mul_le_mul_of_nonneg_left
    (hw.trans (add_le_add le_rfl (common_le_changed π u hu b E f))) (by positivity))
  linarith only [h₃,h₂,changedUnits_budget π u hu b E f]

theorem sparse_changed (h : Large s n) {z : ℝ} {j : ℕ} (hj : j ≤ 8191)
    (hz : z ≤ (overhead n : ℝ)^j * changedUnits π u hu b E f) :
    z ≤ 1/32 * budget π u hu b E f :=
  sparse_share π u hu b E f h hj (le_add_of_nonneg_right (commonUnits_nn _ _ _ _ _ _)) hz

theorem sparse_common (h : Large s n) {z : ℝ} {j : ℕ} (hj : j ≤ 8191)
    (hz : z ≤ (overhead n : ℝ)^j * commonUnits π u hu b E f) :
    z ≤ 1/32 * budget π u hu b E f :=
  sparse_share π u hu b E f h hj (le_add_of_nonneg_left (changedUnits_nn _ _ _ _ _ _)) hz

end
end SFM.Prior.Control.Station
