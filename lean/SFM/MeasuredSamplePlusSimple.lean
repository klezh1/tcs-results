module

public import SFM.MeasuredSamplePlusBudget
public import SFM.InformationCostGuardSimplePlus

/-!
# Purchasing a deterministic front and comparisons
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
  (B : Type) [Fintype B]

theorem buy_simple_plus {A : Part T G ι C} {l : List (SetAt n)}
    (hf : R.Purchase A (3/16) l)
    (more : Reply M.I → List (SetAt n)) (bad : ι → Prop)
    (hlen : ∀ r, ((more r).length : ℝ) ≤ 1/4 * budget π u hu b E f)
    (hbad : (∑ i, (u.rows hu).p i * (if bad i then 1 else 0)) ≤ failure n / 2)
    (save : C g)
    (handle : ∀ v : Desk T G ι C, v.positive → Uniform (M.observation.exactProblem IsSubmodular) π.sample v →
      l ⊆ v.paid → u.paid ⊆ v.paid → (∀ i, 0 < v.weight i → 0 < u.weight i) →
      (∀ i, 0 < v.weight i → ¬bad i ∧
        more (FiniteMenu.observe M.target (π.sample i).val (l ++ u.paid)) ⊆ v.paid) →
      A.paid v b E (Refresh.updated b E f hu K R.center.checked save) →
      L.holds v b E (Refresh.updated b E f hu K R.center.checked save)) :
    ∃ w : Refresh.CachePlan ι B M (C g), R.bought w := by
  exact R.buy_simple_aux B l save (l ++ u.paid) more bad hf.margin_list (more_length hlen)
    (List.Subset.refl _) hbad (fun v hv hu₀ hp hl hs hm' =>
      handle v hv hu₀ hl hp hs hm' (hf.bought hp hl hs))

end
end SFM.Prior.Control.Station
