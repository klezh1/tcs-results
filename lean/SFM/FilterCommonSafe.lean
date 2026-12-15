module
public import SFM.FilterCommonAlarm
public import SFM.PriorCommonRecord
public import SFM.FiniteMenuStationWords

/-!
# Installing a common phase from a successful front packet

An old-shift alarm is tested only at purchase. The resulting permit
certifies the exact ordered shifts on every later surviving diagram.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open Sparse.Parity InformationCost FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {Ω : Type} [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) (Index n) Ω} {R T : E.Row}
    {Z : Finset (Index m)} {W : E.Watch R T Z}
    {g : Ground m} {J : Projection W g}
    {D : Design W.current E.slot n (mesh s)}
    {f : Ω → Addr n → ℝ} {ρ : Labels (Fin n) (Fin m)}
    {rows : Finset Ω} {h : Large s n}
    {β : Type} [LinearOrder β] {r : Fin g.size ↪ β}

theorem SafePhase.of_frame
    {j : Design.Entries (Index m) E.SlotIndex n} {i : D.Groups j}
    {w : Rows (n^2)} {a : D.Word j i}
    (A : Frame J.active.layout r (Design.scale J.active E.slot) Ω)
    (paid : ∀ o ∈ rows, (A.V o).f = table (compose ρ g.labels) (f o))
    (safe : ∀ o ∈ rows, D.missed J.active A j i w h.split_rate.choose o a = 0) :
    SafePhase J D f ρ rows h j i w a := by
  intro _ _ _ _ _ J' D' i' p a' e _ _ _ A' o ho ht
  rw [← p.missed_eq ρ (f o) _ A A' o (paid o ho) ht a a' e]
  exact safe o ho

theorem SafePhase.purchased
    {M : FiniteMenu.Global n} {l : List (Addr n)} {ν : SlabSlack.Law Ω}
    {site : Site ν f M.target l (compose ρ g.labels) J.active.layout}
    {U : site.Measurements r (Design.scale J.active E.slot)}
    {Y : D.Plans J.active}
    (B : D.Launches J.active U Y h.split_rate.choose_spec.1)
    (w : D.PilotWord J.active U)
    (hr : rows ⊆ ν.support) (hsafe : ∀ o ∈ rows, ¬ B.trials.bad w o)
    (c : D.Cell) :
    SafePhase J D f ρ rows h c.1 c.2.1 c.2.2
      (D.decodedOld J.active h.split_rate.choose_spec.1 B.sized w.2.1 c) := by
  apply SafePhase.of_frame U.frame
  · intro o ho
    rw [U.table o (hr ho)]
    funext S
    rw [FiniteMenu.local_some]
    rfl
  · intro o ho
    exact D.old_safe J.active U.frame _ B.sized (B.clear (hsafe o ho)).2.1 c

end
end SFM.LiveProgress.Reset.Projection

namespace SFM.Prior.Control.Station.FrontLaw
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open LiveProgress.Reset LiveProgress.Reset.Projection
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  {R : Station L M π hn t u hu b E f K}
  {h : Large s n} {l : List (SetAt n)} {r : Reply M.I} (D : R.FrontLaw l r)
  (hf : R.Purchase (front T G C π h) (3/16) l)

theorem phase_safe (B : D.Pilots hf) (w : D.Word hf)
    (q : Finset ι) (hr : q ⊆ D.ν.support) (hsafe : ∀ i ∈ q, ¬ B.trials.bad w i)
    (c : (R.design h).Cell) :
    SafePhase R.picture.projection (R.design h) (fun i => (π.sample i).val) g.labels q h
      c.1 c.2.1 c.2.2 ((R.design h).decodedOld R.center.projection.active
        h.split_rate.choose_spec.1 B.sized w.2.1 c) :=
  SafePhase.purchased (h := h) (U := D.values hf) B w hr hsafe c

end
end SFM.Prior.Control.Station.FrontLaw
