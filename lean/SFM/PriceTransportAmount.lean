module

public import SFM.PriceTransportBirth
public import SFM.LiveProgressStamp

/-!
# Reusing a retained stamp as a physical price sampler
-/

@[expose] public section
namespace SFM.Prior.Control.Price
open Finset Budget RestrictionAudit InformationCost LiveProgress PriceTransport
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
    {r : Fin E.live.size ↪ ℕ} {t : Slab.Scale P.projection.active.Index}
    {e : p.last.projection.active.Index ≃ P.projection.active.Index}
    {w : Projection.Field g.size (mesh s) → P.projection.active.Index → ℝ}

def absolute (A : Frame P.projection.active.layout r t ι) (H : p.Paid u E)
    (hn : A.ν = P.law) (ha : A.M = p.amount) (he : p.agrees P t e w A.V) :
    Register.Source s n g.size (fun i => (π.sample i).val) u.paid A := by
  refine p.last.projection.price_source (p.last.design h) g.labels (p.start.board h)
    p.last.screen.touch (Repair.jumpCap s) A (fun i => (π.sample i).val) h p.last.birth.card
    g.size_le (e := e) (w := w) H.valid H.ready (fun i _ => (π.sample i).property)
    ?_ (fun i _ => congrFun ha i) ?_
  · intro i hi
    rw [hn] at hi
    obtain ⟨hk,hw⟩ := (P.kept i).mp hi
    exact H.safe i hw hk
  · rw [hn]; exact he

end
end SFM.Prior.Control.Price
