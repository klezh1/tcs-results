module

public import SFM.SlabLocalCutBill

/-!
# Saving and reusing the actual cut orders

The persistent equality involves the installed watch and the physical
history. It is independent of the temporary ground. An unchanged watch
therefore works through restrictions, contractions and pin changes.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget RestrictionAudit
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T b t : ℕ} {ι : Type} [Fintype ι] {s : Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n}
    {π : Input n ι} {u v : Desk T G ι C} {M : FiniteMenu.Global n}
    {E : Epoch g ι} {f d : File s G ι C g} {hu : u.positive} {hn : 2 ≤ n}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}

namespace Center
variable (P : Center π u hu b E f)

theorem saved_iff (hd : d.registers.watch = some P.anchor.old) :
    d.CutsPaid π b v ↔ P.cuts ⊆ v.paid.toFinset := by
  rw [cuts,P.anchor.position]
  constructor
  · intro h
    exact h _ hd _
  · intro h W he hw
    cases Option.some.inj (hd.symm.trans he)
    exact h

theorem updated_cuts (hd : d.registers =
    f.registers.mark (target π) b u.data.past.time (u.rows hu) E P.checked)
    (hl : P.cutReads ⊆ v.paid) (hp : u.paid ⊆ v.paid) :
    d.CutsPaid π b v := by
  apply (P.saved_iff ?_).mpr (P.reads_pay hl hp)
  rw [hd]
  exact P.anchor.chosen

theorem after_test :
    (f.afterTest π b u.data.past.time (u.rows hu) E K P.checked).CutsPaid π b u ↔
      P.cuts ⊆ u.paid.toFinset :=
  P.saved_iff P.anchor.chosen

theorem existing (h : f.CutsPaid π b u)
    (hr : ¬Refresh.active π b u.data.past.time (u.rows hu) E f) :
    (f.afterTest π b u.data.past.time (u.rows hu) E K P.checked).CutsPaid π b u :=
  P.after_test.mpr (P.unchanged_cuts h (fun h => hr (.inr h)))

theorem refreshed (c : C g)
    (hl : P.cutReads ⊆ v.paid) (hp : u.paid ⊆ v.paid) :
    (Refresh.updated b E f hu K P.checked c).CutsPaid π b v :=
  P.updated_cuts rfl hl hp

end Center

namespace Station
variable {L : Inventory T G ι C} (R : Station L M π hn t u hu b E f K)

theorem cut_cost (h : f.CutsPaid π b u) :
    (R.center.cutReads.length : ℝ) ≤
      (if f.cache = none then s.p 31999937 / 64 else 0) +
        s.p 18370000 / 64 * f.registers.price (target π) b u.data.past.time (u.rows hu) E := by
  rw [Registers.price]
  by_cases hr : f.registers.reset (target π) b u.data.past.time (u.rows hu) E
  · rw [ite_eq_left hr,mul_one]
    by_cases hw : f.registers.watch = none
    · rw [ite_eq_left (R.work.watch.mpr hw)]
      exact R.initial_cuts.trans (le_add_of_nonneg_right (div_nonneg (s.nn _) (by norm_num)))
    obtain ⟨W,hw⟩ := Option.ne_none_iff_exists'.mp hw
    rw [ite_eq_right (show f.cache ≠ none from fun hn => by cases (R.work.watch.mp hn).symm.trans hw),
      zero_add]
    exact R.repaired_cuts h hw
  rw [ite_eq_right hr,mul_zero,add_zero,R.center.unchanged_reads h hr,List.length_nil,Nat.cast_zero]
  split
  · exact div_nonneg (s.nn _) (by norm_num)
  exact le_rfl

theorem cut_price (h : f.CutsPaid π b u) :
    (R.center.cutReads.length : ℝ) ≤
      Refresh.reserved f / 32 +
        s.p 1 * s.p 24277718 * f.registers.price (target π) b u.data.past.time (u.rows hu) E / 64 := by
  refine (R.cut_cost h).trans (add_le_add ?_ ?_)
  · rw [Refresh.reserved]
    split
    · rw [mul_assoc,s.mul]
      linarith only [show s.p 31999937 = s.p (1 + 31999936) by rfl]
    · norm_num
  · rw [s.mul,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (s.mono (by decide)) ?_)
      (by norm_num)
    rw [Registers.price]
    split <;> norm_num

end Station
end
end SFM.Prior.Control
