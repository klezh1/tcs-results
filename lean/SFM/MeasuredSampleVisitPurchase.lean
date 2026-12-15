module

public import SFM.InformationCostLarge
public import SFM.PriorPurchase
public import SFM.RelativeGainRefreshTime

/-!
# Size of a paid deterministic prefix

A purchase using at most the posted budget has fewer addresses than
the polynomial allowance for deterministic work. Its address set may
also be paired with a separately priced transport installation.
-/

@[expose] public section
namespace SFM.Prior.Control.Station

open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)


include R in
theorem budget_bound : budget π u hu b E f ≤ (n:ℝ)^40 := by
  have ho := R.center.ready.opened
  have hscale (i : ℤ) (hi : i ≤ 32000000) : s.p i ≤ n :=
    (s.mono hi).trans_eq (s.unit.trans ho.scale)
  have h₁ := hscale 1 (by decide)
  have h₂ := hscale 24277718 (by decide)
  have h₃ := hscale 31999936 (by decide)
  have ha := Refresh.install_cap π b u.data.past.time (u.rows hu) E f ho
  have hi := (mul_le_mul_of_nonneg_left ha (s.nn 1)).trans
    (mul_le_mul_of_nonneg_right h₁ (pow_nonneg (Nat.cast_nonneg n) _))
  have he : f.registers.price (target π) b u.data.past.time (u.rows hu) E ≤ 1 := by
    unfold Registers.price
    split <;> simp
  have hb := (mul_le_of_le_one_right (mul_nonneg (s.nn 1) (s.nn 24277718)) he).trans
    (mul_le_mul h₁ h₂ (s.nn _) (Nat.cast_nonneg _))
  have hr : Refresh.reserved f ≤ (n:ℝ)*n := by
    unfold Refresh.reserved
    split
    · exact mul_le_mul ((mul_le_of_le_one_left (s.nn _) (by norm_num)).trans h₁)
        h₃ (s.nn _) (Nat.cast_nonneg _)
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hx : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (n:ℝ)^2 ≤ (n:ℝ)^4 :=
    pow_le_pow_right₀ (by linarith only [hx]) (by decide)
  have hk : 3 ≤ (n:ℝ)^2 := by nlinarith
  refine (add_le_add (add_le_add hi hb) hr).trans ?_
  calc
    _ ≤ 3*(n:ℝ)^4 := by linarith only [hp]
    _ ≤ (n:ℝ)^2*n^4 := mul_le_mul_of_nonneg_right hk (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hx]) (by decide)

include R in
theorem card_cap (_h : Large s n) {F : Finset (SetAt n)}
    (hF : (F.card:ℝ) ≤ 1/2 * budget π u hu b E f) : F.card ≤ n^40 := by
  have hi := hF.trans ((mul_le_of_le_one_left (budget_nonneg _ _ _ _ _ _)
    (by norm_num : (1:ℝ)/2 ≤ 1)).trans R.budget_bound)
  exact_mod_cast hi

variable {R} {A : Part T G ι C} {l : List (SetAt n)} {x : ℝ}

theorem Purchase.card (p : R.Purchase A x l) (hx : x ≤ 1) :
    l.toFinset.card ≤ n^40 := by
  have hi := p.cost.trans ((mul_le_of_le_one_left (budget_nonneg _ _ _ _ _ _) hx).trans
    R.budget_bound)
  exact (List.toFinset_card_le l).trans (by exact_mod_cast hi)

theorem Purchase.plus_half (p : R.Purchase A (1/2) l) {q : ℕ}
    (hq : (q:ℝ) ≤ l.toFinset.card + (1/2) * budget π u hu b E f) :
    (q:ℝ) ≤ budget π u hu b E f := by
  have hc : (l.toFinset.card : ℝ) ≤ l.length := Nat.cast_le.mpr (List.toFinset_card_le l)
  linarith only [p.cost,hq,hc]

end
end SFM.Prior.Control.Station
