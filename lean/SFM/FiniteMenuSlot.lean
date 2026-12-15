module

public import SFM.FiniteMenuShortest
public import SFM.EpochCountsStock
public import SFM.CenterUpdateView

/-!
# The paid part of a sparse row

An atom is relevant only if its angle differs from the exterior
constant and its enlarged coordinate can reach inside the row.
All other rows can use the stored thresholds. This criterion is
invariant under changing the names of zero-distance representatives.
-/

@[expose] public section
noncomputable section
namespace SFM.Sparse.Parity
open Finset
open scoped Classical

variable {ι Q : Type} [Fintype ι] [DecidableEq ι] [DecidableEq Q]
    {m : ℕ}

def relevant (q φ : ι → ℝ) (R : ℝ) (p : Fin 2) (u : Rows m) :=
  ∃ i, φ i ≠ R/4 ∧ lo R p u - R/4 < q i ∧ q i < hi R p u + R/4

namespace Plan
variable {q : ι → ℝ} {φ : ℕ → ι → ℝ} {K k : ℕ}
  {R : ℕ → ℝ} {h : ℕ → ℕ} {ζ δ : ℝ} {D : Finset ι}
  (P : Plan q φ K m h R ζ D δ k)

include P in
omit [Fintype ι] [DecidableEq ι] in
theorem relevant_mem (i : Families K) (u : Rows m)
    (hu : relevant q (φ i.1) (R i.1) i.2 u) :
    u ∈ occupied D q (R i.1) m i.2 := by
  obtain ⟨v,hv,hl,hr⟩ := hu
  have hm : v ∈ D := by
    by_contra hn
    exact hv (P.deck.fixed _ i.1.isLt _ hn)
  exact mem_filter.mpr ⟨mem_univ _, v, mem_filter.mpr ⟨hm,hl.le,hr⟩⟩

def row (proj : Finset ι → Q) (i : Families K) (u : Rows m) :=
  if relevant q (φ i.1) (R i.1) i.2 u then P.canonical.addresses i u proj else ∅

def family (proj : Finset ι → Q) (i : Families K) := univ.biUnion (P.row proj i)

def sheet (proj : Finset ι → Q) := univ.biUnion (P.family proj)

theorem family_sub (proj : Finset ι → Q) (i : Families K) :
    P.family proj i ⊆ (occupied D q (R i.1) m i.2).biUnion
      fun u => P.canonical.addresses i u proj := by
  intro v hv
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp hv
  unfold row at hu
  split at hu
  · exact mem_biUnion.mpr ⟨u,P.relevant_mem i u ‹_›,hu⟩
  · exact False.elim (notMem_empty _ hu)

end Plan
end SFM.Sparse.Parity

namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch Sparse
open scoped Classical

variable {L Ω γ : Type} [Fintype L] [Fintype Ω] [Fintype γ] [DecidableEq γ]
    {s : Budget.Scale} {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω}
    {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m}
    (J : Projection W g)
    {k : E.SlotIndex} (D : Design W.current k n (mesh s))
    (ρ : Labels γ (Fin m))

def survey : D.Plans J.active := Classical.choice (D.plans J.active)

def strips : D.Plans J.active := fun j => (survey J D j).canonical

def project := RelativeGain.Masks.project (compose ρ g.labels) J.active.layout.A

def shelf (w : E.SlotIndex) :=
  univ.biUnion fun t : FieldIndex n (Fintype.card (Index m)) =>
    (survey J D (w,t)).sheet (project J ρ)

theorem shelf_sub (w : E.SlotIndex) :
    shelf J D ρ w ⊆ Strips.slotStock (strips J D) (project J ρ) w := by
  intro a ha
  obtain ⟨t,ht,hi⟩ := mem_biUnion.mp ha
  obtain ⟨i,hj,hv⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr ⟨i,hj,
    (survey J D (w,t)).family_sub (project J ρ) i hv⟩⟩

end SFM.LiveProgress.Reset.Projection

namespace SFM.Prior.Control.MemoryAt.View
open Finset RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {g : Ground n} {X : ι → SetAt n} {b : ℕ}
    {A W : MemoryAt s G ι g} (P : View X b A W)
    (h : Large s n)

def strips := Reset.Projection.strips P.projection (P.design h)

def slot := Reset.Projection.shelf P.projection (P.design h) g.labels

theorem slot_sub (w : Position G g) :
    P.slot h w ⊆ Strips.slotStock (P.strips h)
      (RelativeGain.Masks.project (compose g.labels A.E.live.labels)
        P.projection.active.layout.A) w :=
  Reset.Projection.shelf_sub P.projection (P.design h) g.labels w

end SFM.Prior.Control.MemoryAt.View
end
