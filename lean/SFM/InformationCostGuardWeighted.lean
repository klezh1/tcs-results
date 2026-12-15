module
public import SFM.InformationCostGuardStation

/-!
# Charging a guard by the posterior average of its row risks

The physical law may spend different risk allowances on different
input rows. Their weighted sum pays the single final check.
-/

@[expose] public section
namespace SFM.InformationCost.Guarded
open Finset Kernels Prior PolicyTrace MeasuredSample MeasuredSample.Run
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y Z ι D : Type} {S : List Q → Type}
    [Fintype ι] (B : Type) [Fintype B] (y : Y) (ok : ι → Z → Prop)
    (P : Problem Ω Code Q A R Y S) (x : ι → Ω)
    {σ : Type} (u : State ι Q σ) (hu : u.positive)
    {q a : ℕ} (p : Policy Q R Z S u.paid q a) (save : Z → D)

local notation "M₀" => (motor B y ok P x)
local notation "a₀" => (start p (State.weight u))
local notation "T₀" => (withAnswer P (fun _ (_ : Z) => True))
local notation "p₀" => (plan B y ok P x p (State.weight u) save)

open Movement

theorem rejection_weighted [Fintype R] {ε : ℝ} (δ : ι → ℝ)
    (hsum : (∑ i, (u.rows hu).p i * δ i) ≤ ε)
    (hfail : ∀ i, 0 < u.weight i →
      (trial T₀ (x i) p).mean (fun z => if ok i z.answer then 0 else 1) ≤ δ i) :
    RelativeGain.Guard.rejection P x p₀ (repack u none) hu ≤ ε := by
  let ν := u.rows hu
  refine le_trans ?_ hsum
  have flip (r : Prop) : @ite ℝ (¬r) (Classical.propDecidable _) 1 0 =
      (if r then 0 else 1) := by by_cases he : r <;> simp [he]
  unfold RelativeGain.Guard.rejection prob
  simp only [trialLaw,Point,Fintype.sum_prod_type,flag,flip,mul_assoc,← mul_sum]
  simp only [plan,Plan.universal_passes,Plan.universal_likelihood]
  refine sum_le_sum fun i _ => ?_
  change ν.p i * (∑ v : Word R B (q+a+1),
    risk B y ok P x p u.weight i (List.ofFn v)) ≤ ν.p i * δ i
  rcases (ν.nonneg i).eq_or_lt with h0|hi
  · simp only [←h0,zero_mul,le_refl]
  have h := (u.support hu i).mp hi
  rw [row_risk B y ok P x p u.weight i hu.1 h]
  exact mul_le_mul_of_nonneg_left (hfail i h) hi.le

end
end SFM.InformationCost.Guarded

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

theorem adaptive_weighted
    (ht : q+a+1 ≤ n^50)
    (hc : (q : ℝ) ≤ amount + Refresh.reserved f)
    (δ : ι → ℝ) (hsum : (∑ i, (u.rows hu).p i * δ i) ≤ failure n)
    (hfail : ∀ i, 0 < u.weight i →
      (trial T₀ (π.sample i) p).mean (fun z => if ok i z.answer then 0 else 1) ≤ δ i)
    (handle : ∀ (v : Desk T G ι C) (z : Z),
      v.positive → Uniform P₀ π.sample v → u.paid ⊆ v.paid → (∀ i, 0 < v.weight i → 0 < u.weight i) →
      (∀ i, 0 < v.weight i → ok i z ∧
        ∃ r, Follows T₀ (π.sample i) p r ∧ v.paid = addresses u.paid r.log ∧ r.answer = z) →
      L.holds v b E (Refresh.updated b E f hu K R.center.checked (save z))) :
    ∃ w : Refresh.CachePlan ι B M (C g), R.bought w := by
  have hv := Guarded.completed B (∅ : SetAt n) ok P₀ x₀ u hu p save
  have h₀ : Refresh.Offer (π := π) cache₀ b E f hu := by
    refine ⟨ht,Guarded.rejection_weighted B _ ok P₀ x₀ u hu p save δ hsum hfail,?_,?_⟩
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
  apply handle _ z hs.positive hs.uniform hs.paid hs.previous
  intro i hi
  obtain ⟨h₁,h₂⟩ := hrow i hi
  exact ⟨h₁.mp hs.passes,h₂⟩

end
end SFM.Prior.Control.Station
