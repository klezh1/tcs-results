module

public import SFM.PriorSelect
public import SFM.PriorPurchase

/-!
# Comparison measurements after the first addresses are paid

A reply fixes the lottery for all rows sharing it. The next law may
discard more rows, and it may have paid still more addresses.
The receipt must be good for the entire remaining support.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}

variable {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
    {E E' : Epoch g ι} {f d : File s G ι C g} {B : Type} [Fintype B]
    {u v : Desk T G ι C} {hu : u.positive} {hn : 2 ≤ n}

variable {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}

namespace Station

def seen (M : FiniteMenu.Global n) (π : Input n ι) (l : List (SetAt n)) (i : ι) :=
  FiniteMenu.observe M.target (π.sample i).val l

variable (R : Station L M π hn t u hu b E f K)
    (A : Part T G ι C) (l : List (SetAt n))

def supportsExtra (r : Reply M.I) (asks : List (SetAt n)) (bad : ι → Prop) :=
  (asks.length : ℝ) ≤ (1/4) * budget π u hu b E f ∧
  ∀ v : Desk T G ι C, v.positive → Uniform (M.observation.exactProblem IsSubmodular) π.sample v →
    l ++ u.paid ⊆ v.paid → asks ⊆ v.paid →
    (∀ i, 0 < v.weight i → 0 < u.weight i) →
    (∀ i, 0 < v.weight i → E.keep i →
      seen M π (l ++ u.paid) i = r ∧ ¬ bad i) → A.paid v b E R.nextFile

def Supplement :=
  ∀ r : Reply M.I, (∃ i, 0 < u.weight i ∧ seen M π (l ++ u.paid) i = r) →
    ∃ (X : Type) (law : SlabSlack.Law X) (bad : X → ι → Prop) (asks : X → List (SetAt n)),
      (∀ i, 0 < u.weight i → E.keep i → seen M π (l ++ u.paid) i = r →
        law.mean (fun w => if bad w i then 1 else 0) ≤ failure n / 2) ∧
      (∀ w ∈ law.support, R.supportsExtra A l r (asks w) (bad w))

end Station
end
end SFM.Prior.Control
