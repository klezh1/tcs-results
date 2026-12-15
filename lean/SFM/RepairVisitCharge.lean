module

public import SFM.RepairTariff

/-!
# Station payment for physical calibration and deterministic lists

A first installation spends birth credit. Every recalibration,
including the one at birth, spends reset credit. A previously paid
bank incurs neither physical reads nor a new first-stage pilot.
-/

@[expose] public section
namespace SFM.Prior.Control.Station

open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (mesh)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
    {G : Grid s n} {C : Ground n → Type} {g : Ground n}
    {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
    {E : Epoch g ι} {f : File s G ι C g}
    {u : Desk T G ι C} {hu : u.positive} {hn : 2 ≤ n}
    {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    (R : Station L M π hn t u hu b E f K)
    {A W Y Z : MemoryAt s G ι g}
    (P : MemoryAt.View (target π) b A W) (D : MemoryAt.View (target π) b Y Z)
    (h : Large s n) {a : Option ((D.board h).Bank (mesh s))}

include R

theorem tariff_charge
    (hr : f.registers.reset (target π) b u.data.past.time (u.rows hu) E)
    (hfirst : a = none → f.registers.watch = none)
    (hpaid : (P.tariff D h).paidBefore u.paid a) (F : Finset (SetAt n)) :
    ((P.tariff D h).charge u.paid F a : ℝ) ≤ F.card + 1/2 * budget π u hu b E f := by
  have h₁ : 0 ≤ s.p 1 * f.registers.installed (target π) b u.data.past.time (u.rows hu) E := by
    obtain ⟨z,hz⟩ := f.registers.integer (target π) b u.data.past.time (u.rows hu) E
    rw [hz]
    exact mul_nonneg (s.nn _) (Nat.cast_nonneg _)
  have h₂ := mul_nonneg (s.nn 1) (s.nn 24277718)
  have h₃ := mul_nonneg (s.nn 1) (s.nn 31999936)
  rw [budget,Refresh.fee,Registers.price,ite_eq_left hr,mul_one]
  cases a with
  | none =>
    have he := R.work.watch.mpr (hfirst rfl)
    rw [Refresh.reserved,ite_eq_left he]
    refine (P.tariff_fresh D h F u.paid).trans ?_
    linarith only [h₁,h₂,h₃]
  | some a =>
    have hh : (P.tariff D h).Stored u.paid a := hpaid
    refine (P.tariff_stored D h hh F).trans ?_
    rw [Refresh.reserved]
    split <;> linarith only [h₁,h₂,h₃]

theorem tariff_total
    (hr : f.registers.reset (target π) b u.data.past.time (u.rows hu) E)
    (hfirst : a = none → f.registers.watch = none)
    (hpaid : (P.tariff D h).paidBefore u.paid a) {F : Finset (SetAt n)}
    (hF : (F.card : ℝ) ≤ 1/2 * budget π u hu b E f) :
    ((P.tariff D h).charge u.paid F a : ℝ) ≤ budget π u hu b E f := by
  refine (R.tariff_charge P D h hr hfirst hpaid F).trans ?_
  linarith only [hF]

end
end SFM.Prior.Control.Station
