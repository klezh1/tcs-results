module
public import SFM.InformationCostGuardRisk
public import SFM.InformationCostGuardFinish
public import SFM.RelativeGainComplete

/-!
# An adaptive cache purchase

The physical policy may query and signal in arbitrary order. Its last
check either rejects the execution or certifies a common answer for all
remaining posterior rows. The check has no address cost.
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

variable {Z : Type} {q a : ℕ}
  (p : Policy (SetAt n) (Reply M.I) Z M.observation.Label u.paid q a)
  (save : Z → C g) (ok : ι → Z → Prop)

local notation "T₀" => (withAnswer P₀ (fun _ (_ : Z) => True))
local notation "cache₀" => (Guarded.plan B (∅ : SetAt n) ok P₀ x₀ p (u.weight) save)

theorem adaptive
    (ht : q+a+1 ≤ n^50)
    (hc : (q : ℝ) ≤ amount + Refresh.reserved f)
    (hfail : ∀ i, 0 < u.weight i →
      (trial T₀ (π.sample i) p).mean (fun z => if ok i z.answer then 0 else 1) ≤ failure n)
    (handle : ∀ (v : Desk T G ι C) (z : Z),
      v.positive → u.paid ⊆ v.paid → (∀ i, 0 < v.weight i → 0 < u.weight i) →
      (∀ i, 0 < v.weight i → ok i z ∧
        ∃ r, Follows T₀ (π.sample i) p r ∧ v.paid = addresses u.paid r.log ∧ r.answer = z) →
      L.holds v b E (Refresh.updated b E f hu K R.center.checked (save z))) :
    ∃ w : Refresh.CachePlan ι B M (C g), R.bought w := by
  have hv := Guarded.completed B (∅ : SetAt n) ok P₀ x₀ u hu p save
  have h₀ : Refresh.Offer (π := π) cache₀ b E f hu := by
    refine ⟨ht,Guarded.rejection B _ ok P₀ x₀ u hu p save hfail,?_,?_⟩
    · intro l hl hp
      exact le_trans (Nat.cast_le.mpr (hv l hl hp).1) hc
    · intro l hl hp _
      obtain ⟨z,hz,_⟩ := (hv l hl hp).2
      exact ⟨_,hz⟩
  refine R.bought_of_complete cache₀ h₀ ?_
  intro l c hl hs
  obtain ⟨z,hz,hrow⟩ := (hv l hl hs.positive).2
  have he := Option.some.inj (hs.outcome.symm.trans hz)
  rw [he]
  apply handle _ z hs.positive hs.paid hs.previous
  intro i hi
  obtain ⟨h₁,h₂⟩ := hrow i hi
  exact ⟨h₁.mp hs.passes,h₂⟩

end
end SFM.Prior.Control.Station


