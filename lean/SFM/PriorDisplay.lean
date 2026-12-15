module

public import SFM.PriorSupplementPost
public import SFM.PriorStock
public import SFM.LiveProgressCollector

/-!
# The final live measurement interface

The combined inventory has three parts. A deterministic list supplies
the profiles. The comparison ledger records admissible trials at the
supports that need them. The last part is the price at the watched
model. Free visits need all three and buy no further addresses.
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


variable {h : Large s n} {A : Part T G ι C}
variable {l : List (SetAt n)}

def records (A : Part T G ι C) (M : FiniteMenu.Global n) (π : Input n ι)
    (h : Large s n) :=
  ((front T G C π h).pair A).pair (pricePart T G C M π h)

namespace Station
variable (R : Station (records A M π h).inventory M π hn t u hu b E f K)

local notation "fresh" => Refresh.active π b u.data.past.time (u.rows hu) E f

def restock : Prop :=
  (front T G C π h).paid u b E f → A.paid u b E f → (fresh) →
  ∀ l, R.Purchase (front T G C π h) (3/16) l → R.Supplement A l

def recover (B : Type) [Fintype B] : Prop :=
  A.paid u b E f → ¬(fresh) →
    (front T G C π h).paid u b E R.nextFile →
    (pricePart T G C M π h).paid u b E R.nextFile →
    A.paid u b E R.nextFile ∧ decision M B π u hu E

include R

theorem recorded : (records A M π h).paid u b E f :=
  (records A M π h).extract R.work

theorem decide_saved (B : Type) [Fintype B]
    (hp : R.recover B) (ha : ¬(fresh)) :
    R.current ∧ decision M B π u hu E := by
  have hd := R.recorded
  have hf := R.free_front h hd.1.1 ha
  have hc := R.retained_price (Refresh.inactive _ _ _ _ _ _ ha).2
  obtain ⟨hw,hr⟩ := hp hd.1.2 ha hf hc
  exact ⟨fun _ => ⟨⟨hf,hw⟩,hc⟩,hr⟩

theorem purchase_extra (hp : R.restock) (ha : fresh) :
    ∃ l, R.Purchase (front T G C π h) (3/16) l ∧ R.Supplement A l := by
  have hd := R.recorded
  obtain ⟨l,hl⟩ := R.buy_front h hd.1.1
  exact ⟨l,hl,hp hd.1.1 hd.1.2 ha l hl⟩

end Station
end
end SFM.Prior.Control
