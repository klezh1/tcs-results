module

public import SFM.FiniteMenuPurchase
public import SFM.PriorArchive

/-!
# From recurrent sparse receipts to the full query bound

The charged step uses the jointly priced packet. The free step
replays the primary permits and uses the existing strip receipts.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section
open LiveProgress.Reset LiveProgress.Reset.Projection
variable {n T : ℕ} {ι : Type} [Fintype ι] {s : Scale}
  {G : Grid s n} {C : Ground n → Type} {g : Ground n}
  {M : FiniteMenu.Global n} {π : Input n ι} {b t : ℕ}
  {E : Epoch g ι} {f : File s G ι C g} {u v : Desk T G ι C}
  {hu : u.positive} {hn : 2 ≤ n}
  {L : Inventory T G ι C}
  {K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store}
  (R : Station L M π hn t u hu b E f K)
variable {h : Large s n} (S : SideBook G π M h)
namespace SideBook

def operatesAt : Prop :=
  f.StripHistory S u b E →
  (¬ Refresh.active π b u.data.past.time (u.rows hu) E f →
    (front T G C π h).paid u b E R.nextFile → R.QuietStrips S) ∧
  (Refresh.active π b u.data.past.time (u.rows hu) E f →
    ∀ l, ∀ hf : R.Purchase (front T G C π h) (3/16) l,
      ∀ (r : Reply M.I) (D : R.FrontLaw l r) (B : D.Pilots hf),
        Nonempty (D.SparsePlan S hf B))

def Operates :=
  ∀ {T C t u hu b} {g : Ground n} {E : Epoch g ι} {f : File s G ι C g} {K}
      {L : Inventory T G ι C} (R : Station L M π h.two t u hu b E f K), S.operatesAt R

theorem maintained (hM : M.Ready) (H : S.Operates) : S.archive.Maintained := by
  intro T C t u hu b g E f K L R prev
  constructor
  · intro ha hp
    exact R.free_comparisons S prev ha hp (fun hist => (H R hist).1 ha hp)
  · intro ha l hf
    exact R.buy_comparisons S prev hM hf (fun hist => (H R hist).2 ha l hf)

end SideBook

theorem sufficient_of_strip (D : FiniteMenu.Padding.Size n) (hd : D.Large)
    (H : ∀ (G : Grid D.scale D.m) (ι : Type) [Fintype ι] (π : Input D.m ι),
      ∃ S : SideBook G π (FiniteMenu.Global.forSize D.m) hd, S.Operates) :
    Sufficient D := by
  apply sufficient_of_maintenance D hd
  intro G ι _ π
  obtain ⟨S,hS⟩ := H G ι π
  exact ⟨S.archive,S.maintained (FiniteMenu.Global.ready _) hS⟩

end
end SFM.Prior.Control
