module

public import SFM.FiniteMenuLedgerPart
public import SFM.LiveProgressResolve

/-!
# Reading the active comparison receipt

The common calibration phases and the selected offers are recovered
at the current posterior. This uses the final sign history, including
the paid price stamp and comparison invoices.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section
open LiveProgress LiveProgress.Reset InternalPrice
variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u v : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)
variable {h : Large s n} (J : Archive G π M h)

namespace Station

theorem kept_rows : retainedRows u E = R.center.law.support := by
  ext i
  rw [retained_mem,R.center.kept,and_comm]

theorem active_record (hp : (J.part T C).paid u b E R.nextFile) :
    R.picture.record h M u.paid R.center.law.support := by
  rw [← R.kept_rows]
  apply J.supplies
  apply (J.now R).mp hp
  rw [R.kept_rows]
  exact Site.support _

namespace Observed
variable {R} (A : R.Observed h)
local notation "P₀" => R.center.projection.active
local notation "D₀" => R.design h
local notation "Y₀" => R.picture.strips h

def inspect :
    Design.Inspection (k := R.center.birth.slot) P₀ M (fun i => (π.sample i).val)
      E.restriction.labels u.paid R.center.law.support where
  μ := R.center.law
  m := u.paid
  keep := Finset.Subset.refl _
  longer := List.Subset.refl _
  site := (R.center.reached R.work.checked R.readout A.cuts).site
  order := R.center.order
  U := A.V

theorem paid_choices (hp : (J.part T C).paid u b E R.nextFile) :
    ∃ (a : List (BaseField.Instruction (Fin E.live.size) (P₀).Index))
      (W : Install.Lookup (P₀).layout.A (expand E.restriction.labels) a u.paid),
      (∀ w, (D₀).kept P₀ A.V.frame w →
        Nonempty ((D₀).Selected P₀ A.V.frame w (subdivision_pos s n) a W.phase)) ∧
      (∀ j i w, (D₀).CellChoice P₀ A.V.frame Y₀ h.split_rate.choose_spec.1
        (h.boost R.center.birth.card) (MemoryAt.View.size (A :=
          f.registers.visit u.data.past.time (u.rows hu) E)) W.phase j i w a) :=
  (R.active_record J hp).supplies A.inspect

end Observed
end Station
end
end SFM.Prior.Control
