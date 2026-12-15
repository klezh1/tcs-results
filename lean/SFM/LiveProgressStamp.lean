module

public import SFM.PriorPrice
public import SFM.CenterUpdateNode
public import SFM.LiveProgressReprice
public import SFM.FiniteMenuPaidFrame

/-!
# The calibration in a paid price record

The cost is evaluated in the incoming history. The proof uses the
stored hit on this ordinary row, so narrowing a live support does not
change the charge or the guarantee for its surviving members.
-/

@[expose] public section
namespace SFM.Prior.Control.Price
open Finset Budget RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection mesh)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
    {G : Grid s n} {C : Ground n → Type} {g : Ground n}
    {M : FiniteMenu.Global n} {π : Input n ι} {b : ℕ} {h : Large s n}
    {W : MemoryAt s G ι g} (p : Price M π h b W)
    {u : Desk T G ι C} {hu : u.positive} {E : Epoch g ι} {f : File s G ι C g}
    (P : Center π u hu b E f)

def amount (i : ι) := p.stamp.cost (π.sample i).val

theorem paid_amount (H : p.Paid u E) :
    LiveProgress.Reply.Paid (ν := P.law) (f := fun i => (π.sample i).val)
      (l := u.paid) M.sums p.amount :=
  ⟨_,M.measured_sums p.listed,H.available,fun i hi => H.exact i ((P.kept i).mp hi).2⟩

variable {r : Fin E.live.size ↪ ℕ} {t : Slab.Scale P.projection.active.Index}
    {e : p.last.projection.active.Index ≃ P.projection.active.Index}
    {w : Projection.Field g.size (mesh s) → P.projection.active.Index → ℝ}

def agrees (t : Slab.Scale P.projection.active.Index)
    (e : p.last.projection.active.Index ≃ P.projection.active.Index)
    (w : Projection.Field g.size (mesh s) → P.projection.active.Index → ℝ)
    (v : ι → Slab.Visit P.projection.active.layout r) :=
  ∀ i ∈ P.law.support,
    Evaluates (p.last.board h) (Reset.boosted p.last.projection.active p.last.birth.slot
      (s.p (-14912000))) t e w (π.sample i).val (v i)

theorem calibrated {v : ι → Slab.Visit P.projection.active.layout r} (H : p.Paid u E)
    (he : p.agrees P t e w v) (i : ι) (hi : i ∈ P.law.support) :
    Transport.W t.cost (Slab.balanced (v i).g) ≤ p.amount i := by
  obtain ⟨hk,hw⟩ := (P.kept i).mp hi
  exact p.last.projection.price_calibrated (p.last.design h) g.labels (p.start.board h)
    p.last.screen.touch (Repair.jumpCap s) h p.last.birth.card H.valid H.ready
    (π.sample i).property (H.safe i hw hk) (he i hi)

theorem pilot (A : Frame P.projection.active.layout r t ι) (H : p.Paid u E)
    (hn : A.ν = P.law) (ha : A.M = p.amount) (he : p.agrees P t e w A.V) :
    A.PilotCap s w := by
  refine p.last.projection.price_pilot (p.last.design h) g.labels (p.start.board h)
    p.last.screen.touch (Repair.jumpCap s) A (fun i => (π.sample i).val) h p.last.birth.card
    g.size_le (a := p.ticket) (z := p.stamp) (e := e) ?_ (fun i _ => congrFun ha i) ?_
  · intro i hi
    rw [hn] at hi
    obtain ⟨hk,hw⟩ := (P.kept i).mp hi
    exact H.safe i hw hk
  · rw [hn]; exact he

end
end SFM.Prior.Control.Price
