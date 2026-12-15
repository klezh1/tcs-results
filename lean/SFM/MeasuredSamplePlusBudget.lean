module

public import SFM.MeasuredSampleVisitTariff

/-!
# Reserving room for a final deterministic comparison

After a signed front and the transport measurements, the exposed reply
can select one further list of addresses. A common integral allowance
works on every branch, including replies outside the posterior support.
-/

@[expose] public section
namespace SFM.Prior.Control.Station

open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open Kernels MeasuredSample PriceTransport
open CenterUpdate.Host.Epoch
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

  {A : Part T G ι C} {l : List (SetAt n)}

def allowance (π : Input n ι) (u : Desk T G ι C) (hu : u.positive)
    (b : ℕ) (E : Epoch g ι) (f : File s G ι C g) : ℕ :=
  ⌊1/4 * budget π u hu b E f⌋₊

local notation "extra₀" => (allowance π u hu b E f)

theorem more_length {more : Reply M.I → List (SetAt n)}
    (hlen : ∀ r, ((more r).length : ℝ) ≤ 1/4 * budget π u hu b E f) :
    ∀ r, (more r).length ≤ extra₀ :=
  fun r => Nat.le_floor (hlen r)

variable {R}

theorem Purchase.margin (hf : R.Purchase A (3/16) l) {q : ℕ}
    (hq : (q:ℝ) ≤ l.length + 1/2 * budget π u hu b E f) :
    ((q+extra₀:ℕ):ℝ) ≤ budget π u hu b E f := by
  have hn := budget_nonneg π u hu b E f
  have he : (extra₀:ℝ) ≤ 1/4 * budget π u hu b E f :=
    Nat.floor_le (mul_nonneg (by norm_num) hn)
  rw [Nat.cast_add]
  linarith only [hf.cost,hq,hn,he]

theorem Purchase.margin_list (hf : R.Purchase A (3/16) l) :
    ((l.length+extra₀:ℕ):ℝ) ≤ budget π u hu b E f :=
  hf.margin (le_add_of_nonneg_right (mul_nonneg (by norm_num) (budget_nonneg _ _ _ _ _ _)))

theorem Purchase.margin_card (hf : R.Purchase A (3/16) l) {q : ℕ}
    (hq : (q:ℝ) ≤ l.toFinset.card + 1/2 * budget π u hu b E f) :
    ((q+extra₀:ℕ):ℝ) ≤ budget π u hu b E f :=
  hf.margin (hq.trans (add_le_add_left (Nat.cast_le.mpr (List.toFinset_card_le l)) _))

private theorem padded_length {q x r y z : ℕ} (hn : 32 ≤ n)
    (hq : q ≤ n^40) (hx : x ≤ n^40) (hr : r ≤ n)
    (hy : y ≤ n^40) (hz : z ≤ n^40) :
    q + (x+r*(y+z)) + 1 ≤ n^50 := by
  have hp : 1 ≤ n := by omega
  have hu : 1 ≤ n^40 := Nat.one_le_pow _ _ hp
  have hv : n^40 ≤ n*n^40 := Nat.le_mul_of_pos_left _ hp
  have hd := Nat.mul_le_mul hr (Nat.add_le_add hy hz)
  rw [mul_add n] at hd
  have he : 5*(n*n^40) ≤ n^50 := by
    rw [← pow_succ',show 50 = 9 + 41 by decide,pow_add n 9 41]
    exact Nat.mul_le_mul_right _ ((show 5 ≤ (32:ℕ)^9 by decide).trans
      (Nat.pow_le_pow_left hn _))
  omega

variable {α γ κ τ Z : Type} [Fintype α] [Fintype κ] [Fintype τ] [Fintype Z]
    [DecidableEq α] [DecidableEq κ] [DecidableEq τ] [LinearOrder γ]
    {P : Model α (Fin n) γ τ Z} {D : Model α (Fin n) γ κ Z}
    {V : Model.Visit D P} {a : Option (D.Bank V.N)} {q : ℕ}

include R in
theorem padded_time (h : Large s n) (hs : V.Small (n^40)) (hr : V.r+1 ≤ overhead n)
    (hq : (q:ℝ) ≤ budget π u hu b E f) :
    q + V.lengthBits a + 1 ≤ n^50 := by
  have hx : q ≤ n^40 := by exact_mod_cast hq.trans R.budget_bound
  have hb : V.bankB a ≤ n^40 := by
    cases a
    · exact hs.bankBits
    · exact Nat.zero_le _
  exact padded_length h.hn hx hb (hr.trans (Repair.Limits.overhead_le h)) hs.signals hs.phases

end
end SFM.Prior.Control.Station
