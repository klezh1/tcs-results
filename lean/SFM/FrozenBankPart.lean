module

public import SFM.FrozenBankRenew
public import SFM.SlabLocalCutPart

/-!
# Deterministic purchase for the full primary stock

The ordinary threshold cuts are obtained first. A single physical list
pays both the cut record and the primary record. The initial purchase
uses the reserve, a true reset uses the reset fee, and a quiet visit
uses no primary measurements even when the temporary labels change.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T b t : ℕ} {ι : Type} [Fintype ι] {s : Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n}
    {π : Input n ι} {u : Desk T G ι C} {M : FiniteMenu.Global n}
    {E : Epoch g ι} {f : File s G ι C g} {hu : u.positive} {hn : 2 ≤ n}
    {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    (R : Station L M π hn t u hu b E f K) (h : Large s n)

theorem primary_price (hp : f.PrimaryPaid π h b u) :
    ((R.primaryReads h).length : ℝ) ≤ (1/32) * budget π u hu b E f := by
  have hi : 0 ≤ s.p 1 * f.registers.installed (target π) b u.data.past.time (u.rows hu) E := by
    obtain ⟨z,hz⟩ := f.registers.integer (target π) b u.data.past.time (u.rows hu) E
    rw [hz]
    exact mul_nonneg (s.nn _) (Nat.cast_nonneg _)
  have hv : 0 ≤ Refresh.reserved f := by
    rw [Refresh.reserved]
    split
    · exact mul_nonneg (mul_nonneg (by norm_num) (s.nn _)) (s.nn _)
    · exact le_rfl
  rw [budget,Refresh.fee,Registers.price]
  by_cases hr : f.registers.reset (target π) b u.data.past.time (u.rows hu) E
  · rw [ite_eq_left hr,mul_one,s.mul]
    by_cases hw : f.registers.watch = none
    · rw [Refresh.reserved,ite_eq_left (R.work.watch.mpr hw),mul_assoc (1/2 : ℝ),s.mul]
      apply (R.primary_init h).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (add_nonneg hi (s.nn (1+24277718)))) (by norm_num : (0:ℝ) ≤ 1/32))
      rw [show s.p 31999937 = s.p (1 + 31999936) by rfl]
      exact le_of_eq (by ring)
    · obtain ⟨W,hw⟩ := Option.ne_none_iff_exists'.mp hw
      apply (R.repaired_primary h hp hw).trans
      rw [one_div,inv_mul_eq_div,le_div_iff₀ (by norm_num : (0:ℝ) < 32),mul_comm]
      exact (s.step_le (show (18369001 : ℤ) < 1+24277718 by decide)).trans
        ((le_add_of_nonneg_left hi).trans (le_add_of_nonneg_right hv))
  · rw [ite_eq_right hr,mul_zero,R.quiet_primary_reads h hp hr,List.length_nil,Nat.cast_zero]
    linarith only [hi,hv]

theorem purchase_primary_cuts (hc : f.CutsPaid π b u) (hp : f.PrimaryPaid π h b u) :
    R.Purchase ((cutPart T G C π).pair (primaryPart T G C π h)) (1/16)
      (R.center.cutReads ++ R.primaryReads h) where
  cost := by
    rw [List.length_append,Nat.cast_add]
    linarith only [(R.purchase_cuts hc).cost,R.primary_price h hp]
  pays hu' hl hw := by
    have hc' : R.center.cutReads ⊆ _ := fun _ hx ↦ hl (List.mem_append_left _ hx)
    have hp' : R.primaryReads h ⊆ _ := fun _ hx ↦ hl (List.mem_append_right _ hx)
    exact ⟨(R.purchase_cuts hc).pays hu' hc' hw,
      R.after_primary h (R.primary_paid h hu' hc' hp')⟩

theorem buy_primary_cuts (hc : f.CutsPaid π b u) (hp : f.PrimaryPaid π h b u) :
    R.Buys ((cutPart T G C π).pair (primaryPart T G C π h)) (1/16) :=
  ⟨_,R.purchase_primary_cuts h hc hp⟩

theorem buy_primary (hc : f.CutsPaid π b u) (hp : f.PrimaryPaid π h b u) :
    R.Buys (primaryPart T G C π h) (1/16) :=
  let p := R.purchase_primary_cuts h hc hp
  ⟨_,p.cost,fun h₁ h₂ h₃ ↦ (p.pays h₁ h₂ h₃).2⟩

end
end SFM.Prior.Control.Station
