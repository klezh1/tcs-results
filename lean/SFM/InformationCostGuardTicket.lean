module
public import SFM.InformationCostGuardStation
public import SFM.RestrictionAuditSetupTrace

/-!
# Adaptive installation with certified charges

The ticket, the supporting addresses and its physical affine charge
are public. The terminal check guarantees both calibration and exactness
of that charge on all surviving rows.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open Kernels PolicyTrace MeasuredSample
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
  (B : Type) [Fintype B]

local notation "P₀" => (M.observation.exactProblem IsSubmodular)
local notation "x₀" => (π.sample)
local notation "amount" => (Refresh.fee π b u.data.past.time (u.rows hu) E f)
open FiniteMenu PriceTransport

variable {α Y : Type} {A : Setup.Offer α Y} {q a : ℕ}
  {φ : Finset α → SetAt n} {o : Option (SetAt n)}
  {ν : SlabSlack.Law ι}

local notation "form₀" => (Form (SetAt n))
local notation "table₀" => (fun i : ι => localTable φ o (Subtype.val (π.sample i)))

theorem read_ticket
    (D : A.Reader ν π.sample φ o u.paid M.aggregate M.target q a)
    (save : Y × form₀ → C g) (good : ι → Y → Prop)
    (ht : q+a+1 ≤ n^50)
    (hc : (q : ℝ) ≤ amount + Refresh.reserved f)
    (hν : ∀ i, 0 < u.weight i → i ∈ ν.support)
    (hfail : ∀ i, 0 < u.weight i → A.result (table₀ i) (miss (good i)) ≤ failure n)
    (handle : ∀ (v : Desk T G ι C) (z : Y × form₀),
      v.positive → u.paid ⊆ v.paid → (∀ i, 0 < v.weight i → 0 < u.weight i) →
      A.paidAt φ o M.aggregate v.paid z →
      (∀ i, 0 < v.weight i → good i z.1 ∧ z.2.eval (π.sample i).val = A.charge z.1 (table₀ i)) →
      L.holds v b E (Refresh.updated b E f hu K R.center.checked (save z))) :
    ∃ w : Refresh.CachePlan ι B M (C g), R.bought w := by
  refine R.adaptive B D.policy save (Setup.Offer.Reader.Valid A φ o π.sample good)
    ht hc ?_ ?_
  · exact fun i hi => (D.failure (hν i hi) good).trans_le (hfail i hi)
  intro v z hv hp hr hz
  refine handle v z hv hp hr ?_ (fun i hi => (hz i hi).1)
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hv.2.ne'
  obtain ⟨r,hw,hp',he⟩ := (hz i ((hv.1 i).lt_of_ne hi.symm)).2
  rw [hp',←he]
  exact D.safe_trace hw

end
end SFM.Prior.Control.Station
