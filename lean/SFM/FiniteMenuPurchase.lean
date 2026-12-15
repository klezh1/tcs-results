module

public import SFM.FiniteMenuQuietReceipt
public import SFM.FiniteMenuParcelJoint

/-!
# Servicing one whole comparison record

The old words constrain only the stored sparse shifts. Primary
experiments use the same trial law as on a fresh installation.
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

namespace Station.FrontLaw
variable {R} {l : List (SetAt n)} {r : Reply M.I} (D : R.FrontLaw l r)
  (hf : R.Purchase (front T G C π h) (3/16) l) (B : D.Pilots hf)

theorem combine (H : f.PrimaryHistory h π M u b E) (hM : M.Ready)
    (A : D.SparsePlan S hf B) :
    ∃ Z : D.Bill hf, D.Reissues S.archive B Z A.old := by
  choose a ha using D.reserve_primary hf B hM H
  refine ⟨D.joint hf a A.parcels,?_⟩
  intro w agree m q hl hp hr good fund
  have primary := ha w m q hl (fun _ hi => hp (List.mem_append.mpr (.inl hi))) hr good
    (fund.restrict (fun _ hi => List.mem_append.mpr (.inl hi)) (List.Subset.refl _) (Subset.refl _))
  have strips := A.serve w agree m q hl (fun _ hi => hp (List.mem_append.mpr (.inr hi))) hr good
    (fund.restrict (fun _ hi => List.mem_append.mpr (.inr hi)) (List.Subset.refl _) (Subset.refl _))
  exact ⟨Design.source_of _ _ (D.values hf) hl hr,primary,strips⟩

end Station.FrontLaw

namespace Station

theorem buy_comparisons (hJ : (S.archive.part T C).paid u b E f)
    (hM : M.Ready) {l : List (SetAt n)}
    (hf : R.Purchase (front T G C π h) (3/16) l)
    (install : f.StripHistory S u b E →
      ∀ (r : Reply M.I) (D : R.FrontLaw l r) (B : D.Pilots hf),
        Nonempty (D.SparsePlan S hf B)) :
    R.Supplement (S.archive.part T C) l := by
  obtain ⟨primary,strips⟩ := R.comparison_history S hJ
  apply S.archive.renew R hf hM
  intro r D B
  obtain ⟨A⟩ := install strips r D B
  obtain ⟨Z,hZ⟩ := D.combine S hf B primary hM A
  exact ⟨A.old,Z,A.usable,hZ⟩

end Station
end
end SFM.Prior.Control
