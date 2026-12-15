module

public import SFM.RelativeGainMaskLoad

/-!
# Reuse outside both sparse invoices

The charged comparison paths suffice. An unpaid row has no active
label or has the same ticket, keys and guards as its previous copy.
-/

@[expose] public section
namespace SFM.Prior.Control.Station
open LiveProgress.Reset LiveProgress.Reset.Projection Sparse.Parity
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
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

  (h : Large s n) {Y W : MemoryAt s G ι g} (P : MemoryAt.View (target π) b Y W)
  (hY : f.registers.latest = some Y)

local notation "A₀" => f.registers.visit u.data.past.time (u.rows hu) E
local notation "R₀" => f.registers.reset (target π) b u.data.past.time (u.rows hu) E
local notation "D₀" => R.design h
local notation "V₀" => R.center.projection.active
local notation "h₀" => R.last_birth hY

theorem same_or_empty (hW : f.registers.watch = some W)
    (j : Design.Entries (Index g.size) (MemoryAt.Position G g) n)
    (i : (D₀).Groups j) (w : Rows (n^2)) (hf : ¬ R.fullRows h P hY j i w)
    (hp : ¬ R.patchRows h P hY j i w) :
    ¬ ((D₀).rowSupport V₀ j i w).Nonempty ∨
      ∃ k : (P.resident R.picture h₀ h).Groups j,
      ∃ p : SameStrip (P.project R.picture h₀) R.picture.projection
        (P.resident R.picture h₀ h) D₀ j k i w, p.Guard h := by
  refine or_iff_not_imp_left.mpr ?_
  intro hz
  have hn : ¬ changedSlot π u hu b E f Y j.1 := fun hw => hp ⟨hf,not_not.mp hz,hw⟩
  have hs : G.radius j.1.1 ≤ s.p (-960000) →
      Y.piece (target π) b j.1 = (A₀).piece (target π) b j.1 :=
    fun hl => (not_not.mp (fun he => hn (.inl ⟨hl,he⟩))).symm
  by_cases hr : R₀
  · have hg : G.radius j.1.1 ≤ s.p (-11000000) :=
      (lt_of_not_ge (fun hm => hn (.inr ⟨hr,hm⟩))).le
    have ht : (D₀).height j i ≤ s.p (-11000000) :=
      (((D₀).sheets.grid j.1).period_le (j := j.2.1)
        (Design.half_slope _ _) i.1.isLt).trans hg
    apply P.reset_guard R.picture h₀ h j i w (R.work.ready.recent Y hY).2.2.2 hs ht
    exact fun hc => hf ⟨hr,ht.trans ((s.mono (by decide)).trans (Repair.third s).1),hc⟩
  · have he : W = R.center.anchor.old := Option.some.inj
      (hW.symm.trans (R.center.anchor.quiet hr))
    subst W
    exact P.quiet_guard h₀ h j w R.picture i (R.work.recent Y hY) hs

end
end SFM.Prior.Control.Station
