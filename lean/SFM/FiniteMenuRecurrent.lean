module

public import SFM.FiniteMenuPortableStrip
public import SFM.FiniteMenuPrimaryPlan
public import SFM.FiniteMenuLedgerSource
public import SFM.FiniteMenuLedgerObserved
public import SFM.FiniteMenuSideBook

/-!
# Recurrent comparison invariant

A permit remembers how to replay its tests under a later compatible
projection. The auxiliary book holds the common shifts that can
survive a local change of the sparse support.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section
open LiveProgress.Reset LiveProgress.Reset.Projection

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Scale} {G : Grid s n}
    {g : Ground n} {M : FiniteMenu.Global n} {π : Input n ι} {b : ℕ} {h : Large s n}
    {A W : MemoryAt s G ι g} (P : MemoryAt.View (target π) b A W)
    (S : SideBook G π M h) (m : List (SetAt n)) (q : Finset ι)

namespace MemoryAt.View

def primaries (h : Large s n) (M : FiniteMenu.Global n) :=
  ∀ w, PortablePrimary P.projection (P.design h) M
    (fun i => (π.sample i).val) g.labels m q w

def stripsPaid (h : Large s n) (M : FiniteMenu.Global n) :=
  ∀ j i w, PortableStrip P.projection (P.design h) M
    (fun i => (π.sample i).val) g.labels m q h g.size_le P.birth.card j i w

def observed (M : FiniteMenu.Global n) :=
  Design.Source (k := P.birth.slot) P.projection.active M
    (fun i => (π.sample i).val) A.E.restriction.labels m q

end MemoryAt.View

namespace SideBook

def archive : Archive G π M h where
  held P l r :=
    P.observed l r M ∧ P.primaries l r h M ∧ P.stripsPaid l r h M ∧ S.held P l r
  restrict := by
    rintro _ _ _ _ _ _ _ _ _ ⟨source,primary,sparse,book⟩ hp hr
    exact ⟨fun ν z hx hl => source ν z (hx.trans hr) (List.Subset.trans hp hl),
      fun w => PortablePrimary.restrict (@primary w) hp hr,fun j i w => PortableStrip.restrict (@sparse j i w) hp hr,
      S.restrict book hp hr⟩
  supplies := by
    rintro _ _ _ _ _ _ _ ⟨source,primary,sparse,_⟩
    exact ⟨source,fun w => PortablePrimary.now (@primary w),fun j i w => PortableStrip.now (@sparse j i w)⟩

end SideBook
end
end SFM.Prior.Control
