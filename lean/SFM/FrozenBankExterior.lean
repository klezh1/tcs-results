module

public import SFM.FiniteMenuSlot
public import SFM.FiniteMenuConstantCuts

/-!
# Exterior sparse strips use already measured threshold cuts

On an irrelevant row every label either has angle equal to the exterior
constant or lies entirely to one side of the row. Both strip masks are
then upper sets of the physical position, as are their intersection and
union. Taking the least occupied position also handles a strict cut.
-/

@[expose] public section
noncomputable section
namespace SFM.Sparse.Parity
open Finset Folds Widths
open scoped Classical

variable {ι Q : Type} [Fintype ι] [DecidableEq ι] [DecidableEq Q]
  {q φ : ι → ℝ} {R : ℝ} {p : Fin 2} {m : ℕ} {u : Rows m}

def Upper (q : ι → ℝ) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ j, q i ≤ q j → j ∈ S

omit [Fintype ι] in
theorem Upper.inter {S T : Finset ι} (hs : Upper q S) (ht : Upper q T) : Upper q (S ∩ T) :=
  fun i hi j hj ↦ mem_inter.mpr ⟨hs i (mem_inter.mp hi).1 j hj,ht i (mem_inter.mp hi).2 j hj⟩

omit [Fintype ι] in
theorem Upper.union {S T : Finset ι} (hs : Upper q S) (ht : Upper q T) : Upper q (S ∪ T) :=
  fun i hi j hj ↦ mem_union.mpr ((mem_union.mp hi).imp (fun hh ↦ hs i hh j hj)
    (fun hh ↦ ht i hh j hj))

omit [DecidableEq ι] in
theorem Upper.cut {S : Finset ι} (hs : Upper q S) (hne : S.Nonempty) :
    ∃ t, S = upperSet q t := by
  obtain ⟨i,hi,h⟩ := exists_min_image S q hne
  refine ⟨q i,?_⟩
  ext j
  rw [mem_upperSet]
  exact ⟨h j,hs i hi j⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem exterior (hr : ¬relevant q φ R p u) (hb : ∀ i, |φ i| ≤ R/4)
    {a b : ℝ} (ha : lo R p u ≤ a) (hab : a < b) (hc : b ≤ hi R p u) (i : ι) :
    (b ≤ q i + φ i ↔ b ≤ q i + R/4) ∧
    (a < q i - φ i ↔ a < q i - R/4) := by
  by_cases he : φ i = R/4
  · rw [he]
    simp
  have hd := abs_le.mp (hb i)
  by_cases hl : lo R p u - R/4 < q i
  · have h : hi R p u + R/4 ≤ q i := le_of_not_gt fun h ↦ hr ⟨i,he,hl,h⟩
    constructor <;> constructor <;> intro <;> linarith
  · constructor <;> constructor <;> intro <;> linarith

namespace Plan

variable {q : ι → ℝ} {φ : ℕ → ι → ℝ} {K m k : ℕ}
    {R : ℕ → ℝ} {h : ℕ → ℕ} {ζ δ : ℝ} {D : Finset ι}
    (P : Plan q φ K m h R ζ D δ k) (proj : Finset ι → Q)

omit [DecidableEq ι] in
theorem quiet_masks (v : Families K) (u : Rows m)
    (hr : ¬relevant q (φ v.1) (R v.1) v.2 u)
    (j : Fin (P.strips v u).length) :
    Upper q (Repair.leftMask q (φ v.1) (P.strips v u) j) ∧
    Upper q (Repair.rightMask q (φ v.1) (P.strips v u) j) := by
  obtain ⟨_,_,ha,hab,hb⟩ := Repair.window_mem (P.valid v u) (List.get_mem _ j)
  have hh := exterior hr (P.deck.bands _ v.1.isLt).bound ha hab hb
  constructor
  · intro i hi j hj
    rw [Repair.leftMask,mem_upperSet,Pi.add_apply,(hh _).1] at hi ⊢
    exact hi.trans (add_le_add_left hj _)
  · intro i hi j hj
    rw [Repair.rightMask,Folds.mem_above,Pi.sub_apply,(hh _).2] at hi ⊢
    exact hi.trans_le (sub_le_sub_right hj _)

theorem quiet_addresses (v : Families K) (u : Rows m)
    (hr : ¬relevant q (φ v.1) (R v.1) v.2 u)
    {M : Finset Q} (hM : ∀ S, Upper q S → proj S ∈ M) :
    P.addresses v u proj ⊆ M := by
  intro x hx
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
  obtain ⟨hl,hr'⟩ := P.quiet_masks v u hr j
  simp only [Repair.four,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl
  · exact hM _ hl
  · exact hM _ hr'
  · exact hM _ (hl.inter hr')
  · exact hM _ (hl.union hr')

theorem row_coverage (v : Families K) (u : Rows m)
    {M : Finset Q} (hM : ∀ S, Upper q S → proj S ∈ M) :
    P.canonical.addresses v u proj ⊆ P.row proj v u ∪ M := by
  by_cases hr : relevant q (φ v.1) (R v.1) v.2 u
  · rw [row,ite_eq_left hr]
    exact subset_union_left
  exact (P.canonical.quiet_addresses proj v u hr hM).trans subset_union_right

end Plan
end SFM.Sparse.Parity

namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch Sparse Repair.Dyadic
open scoped Classical

variable {L Ω γ K : Type} [Fintype L] [Fintype Ω] [Fintype γ] [DecidableEq γ]
    {s : Budget.Scale} {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω}
    {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m}
    (J : Projection W g)
    {k : E.SlotIndex} (D : Design W.current k n (mesh s))
    (ρ : Labels γ (Fin m)) (x : Repair.Layout (Fin m) K)

theorem shelved (hx : x.pos = W.position) (w : E.SlotIndex) :
    Strips.slotStock (strips J D) (project J ρ) w ⊆
      shelf J D ρ w ∪ Repair.cuts (expand ρ ∅) (Projection.blocks ρ) (size (mesh s)) x := by
  have hM : ∀ S, Parity.Upper J.active.layout.q S →
      project J ρ S ∈ Repair.cuts (expand ρ ∅) (Projection.blocks ρ) (size (mesh s)) x := by
    intro S hs
    rcases eq_empty_or_nonempty S with rfl|hne
    · exact J.pin_cut ρ x hx
    obtain ⟨t,rfl⟩ := hs.cut hne
    exact J.cut_real ρ x hx t
  intro a ha
  obtain ⟨t,ht,hu⟩ := mem_biUnion.mp ha
  obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hu
  obtain ⟨u,_,hr⟩ := mem_biUnion.mp hv
  rcases mem_union.mp ((survey J D (w,t)).row_coverage (project J ρ) i u hM hr) with h | h
  · exact mem_union_left _ (mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr ⟨i,hi,
      mem_biUnion.mpr ⟨u,mem_univ _,h⟩⟩⟩)
  exact mem_union_right _ h

end SFM.LiveProgress.Reset.Projection
end
