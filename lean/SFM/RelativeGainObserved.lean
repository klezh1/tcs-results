module

public import SFM.LiveProgressAdjust
public import SFM.RelativeGainSparseChoices

/-!
# Installing the winning sparse observations

The sign of the exchange measurement is tested on the very same
tickets for which the physical price records have been booked.
Selection requires no positivity. Its use in a pressure comparison
is reserved for a branch at which the adjusted scale is positive.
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

namespace Observed
variable {R h} (A : R.Observed h)

open BaseField InternalPrice

omit [Fintype ι] in
theorem labels (E : Epoch g ι) : Fintype.card (Fin E.restriction.size) ≤ n :=
  (Fintype.card_fin _).le.trans E.restriction.size_le

abbrev Tickets : Prop :=
  Receipts.Installed (R := D₀) (ha := R.center.admitted) h.split_rate.choose_spec.1
    (h.boost R.center.birth.card) (labels E) A.V Y₀

abbrev Winners : Prop :=
  Receipts.Winning (R := D₀) (ha := R.center.admitted) (U := A.V) (Y := Y₀)
    h.split_rate.choose_spec.1 (h.boost R.center.birth.card) (labels E) A.Q

theorem choose_tickets (hM : M.Sized) (hf : (front T G C π h).paid u b E R.nextFile)
    (hi : A.Tickets) :
    ∃ Q : Strips.Decisions A.V.frame Y₀, (A.adjust hM hf Q).Winners :=
  (R.front_receipts h hM hf).select (ha := R.center.admitted)
    h.split_rate.choose_spec.1 (h.boost R.center.birth.card) (labels E) hM hi

theorem strips_at (B : Type) [Fintype B] (hp : A.V.frame.Positive) (hM : M.Sized)
    (hf : (front T G C π h).paid u b E R.nextFile)
    (hd : FiniteMenu.Listed M.numbers (Sparse.SceneScale.floor s)⁻¹)
    (outside : A.Exterior B hp) (hw : A.Winners) :
    Nonempty (A.StripsAt B hp h.split_rate.choose) := by
  obtain ⟨a,W,y,t,hw⟩ := hw
  have ne : Nonempty (Fin E.live.size) := ⟨⟨0,R.dimension⟩⟩
  let S := h.split_rate.choose_spec.1
  have hc := h.boost R.center.birth.card
  let clocks := fun j i => Classical.choice
    ((D₀).clock P₀ A.V.frame Y₀ A.Q j i S hc (labels E) (y j i) (t j i))
  refine ⟨fun j i => (D₀).tile P₀ A.V.frame Y₀ A.Q j i S hc (labels E)
    (y j i) (t j i) (clocks j i),fun _ _ => rfl,?_⟩
  intro j i
  exact (R.front_receipts h hM hf).present_sparse (ha := R.center.admitted)
    B hp A.on_rows A.paid h R.center.anchor.slab_count outside A.Q j i S hc (labels E)
    (y j i) (t j i) (clocks j i) R.center.birth.card (R.picture.screen.sites R.picture.count)
    hM hd W (hw j i).1 (R.entry_card h) (R.factors h) A.sum (hw j i).2

end Observed
end
end SFM.Prior.Control.Station
