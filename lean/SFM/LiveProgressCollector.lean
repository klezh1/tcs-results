module

public import SFM.LiveProgressPortfolio
public import SFM.CenterUpdateOutside
public import SFM.RestrictionAuditPreMenu

/-!
# From the installed comparison presentations to the live decision

The comparison records need to supply only the two presentation
families. Selection of a public candidate, or of a common paid
optimizer at a zero measurement, is proved here using the actual
front and price receipts. The dyadic degree is fixed by the padded
size before the trial observations are drawn.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open Finset RestrictionAudit InformationCost LiveProgress LiveProgress.Reset
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection mesh)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {C : Ground n → Type} {g : Ground n} {b t : ℕ}
    {M : FiniteMenu.Global n} {π : Input n ι} {u : Desk T G ι C}
    {hu : u.positive} {hn : 2 ≤ n} {E : Epoch g ι} {f : File s G ι C g}
    {L : Inventory T G ι C}
    {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
    (R : Station L M π hn t u hu b E f K) (h : Large s n)

local notation "P₀" => R.center.projection.active
local notation "D₀" => R.design h
local notation "Y₀" => R.picture.strips h
local notation "t₀" => Design.scale P₀ R.center.birth.slot
local notation "w₀" => Design.both D₀ P₀

variable (B : Type) [Fintype B]

/-- The remaining local comparison obligation after the front and
absolute-price receipts. A zero measurement has no such obligation. -/
def Presentations : Prop :=
  ∀ A : R.Observed h, ∀ hp : A.V.frame.Positive,
    Nonempty (A.Primary B hp) ∧ Nonempty (A.StripsAt B hp h.split_rate.choose)

theorem decide_portfolio (hM : M.Ready)
    (hl : ∀ i : ℤ, -2^64 ≤ i → i ≤ 2^64 → FiniteMenu.Listed M.numbers (s.p i))
    (hf : (front T G C π h).paid u b E R.nextFile)
    (hp : (pricePart T G C M π h).paid u b E R.nextFile)
    (present : R.Presentations h B) :
    Station.decision M B π u hu E := by
  obtain ⟨A⟩ := R.observe_price h hM.sized (hl _ (by decide) (by decide))
    (hl _ (by decide) (by decide)) (hl _ (by decide) (by decide)) hf hp
  apply A.decide B
  intro hv slabs
  obtain ⟨⟨primary⟩,⟨strips⟩⟩ := present A hv
  exact A.data B hv hM.sized hf (A.outside B hv hM hf) slabs primary
    (h.split_rate.choose_spec.2.2 _ _ R.center.birth.card (D₀).tick)
    h.split_rate.choose_spec.2.1 strips

theorem collect
    (base : ∀ A : R.Observed h, ∀ hp : A.V.frame.Positive, Nonempty (A.Primary B hp))
    (sparse : ∀ A : R.Observed h, ∀ hp : A.V.frame.Positive,
      Nonempty (A.StripsAt B hp h.split_rate.choose)) :
    R.Presentations h B :=
  fun A hp => ⟨base A hp,sparse A hp⟩

end
end SFM.Prior.Control.Station
