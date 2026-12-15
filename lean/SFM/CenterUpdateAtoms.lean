module

public import SFM.CenterUpdateOrder

/-!
# Atoms of the surviving slabs

The live ground set has one label for each non-pinned retained class.
The construction can also be applied to any relabeling of these vertices.
A singleton off the surviving slabs and a connected component inside a
surviving slab are treated uniformly by taking the image of the map
that sends a label to its whole atom.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current
open Finset Budget Layers
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Scale}
    (H : Current s V Ω σ κ)

structure Active (α : Type*) where
  vertex : α → V
  live : ∀ x, H.live (vertex x)
  apart : ∀ x y, x ≠ y → H.now.raw (vertex x) (vertex y) ≠ 0

def chosen := univ.filter fun i => H.live i ∧ H.reset.rep H.priority i = i

def selected : H.Active H.chosen where
  vertex i := i.val
  live i := (mem_filter.mp i.property).2.1
  apart i j hn := by
    intro hh
    exact hn (Subtype.ext (((mem_filter.mp i.property).2.2.symm).trans
      ((H.reset.rep_eq H.priority ((H.gap_zero _ _).mp hh)).trans
        (mem_filter.mp j.property).2.2)))

theorem represents {i : V} (hi : H.live i) :
    ∃ j : H.chosen, H.now.raw i (H.selected.vertex j) = 0 := by
  have hh := (H.gap_zero i _).mpr (H.reset.rep_zero H.priority i)
  have ht := H.now.q_gap i (H.reset.rep H.priority i)
  rw [hh,abs_nonpos_iff,sub_eq_zero] at ht
  have hl : H.live (H.reset.rep H.priority i) := by
    unfold live
    rw [← ht]
    exact hi
  exact ⟨⟨_,mem_filter.mpr ⟨mem_univ _,hl,H.reset.rep_idem H.priority i⟩⟩,hh⟩

namespace Active

variable {H} (P : H.Active α)

theorem injective : Function.Injective P.vertex := by
  intro x y h
  by_contra hn
  exact P.apart x y hn (by rw [h,H.now.raw_pseudo.self])

def distance (x y : α) := H.birth.d (P.vertex x) (P.vertex y)

theorem pseudo : IsPseudometric P.distance where
  self _ := H.birth.d_pseudo.self _
  symm _ _ := H.birth.d_pseudo.symm _ _
  triangle _ _ _ := H.birth.d_pseudo.triangle _ _ _

variable [Fintype α]

def region (z : σ) := univ.filter fun x => H.tag (P.vertex x) = some z

theorem mem_region {z : σ} {x : α} : x ∈ P.region z ↔ H.tag (P.vertex x) = some z := by
  simp [region]

theorem region_bound (z : σ) : ((P.region z).card : ℝ) ≤ s.p 32000 := by
  refine le_trans (Nat.cast_le.mpr ?_) (H.small z)
  refine card_le_card_of_injOn P.vertex (fun x hx => ?_) P.injective.injOn
  exact H.intervals.mem_labels.mpr (H.tag_eq.mp (P.mem_region.mp hx)).1

variable [DecidableEq α]

def forest (z : σ) : Forest P.distance (s.p (-31680000)) (P.region z) :=
  Classical.choice (Forest.exists_partition P.pseudo (s.nn _) _)

/-- For a treated vertex, the chosen member of the forest is its unique
component by cut disjointness. -/
def part (x : α) :=
  if h : ∃ z, x ∈ P.region z then
    ((P.forest h.choose).full x h.choose_spec).choose
  else {x}

theorem part_some {x : α} {z : σ} (hx : H.tag (P.vertex x) = some z) :
    P.part x ∈ (P.forest z).parts ∧ x ∈ P.part x := by
  unfold part
  split
  · rename_i h
    have he : z = h.choose := Option.some.inj (hx.symm.trans (P.mem_region.mp h.choose_spec))
    rw [he]
    exact ((P.forest h.choose).full x h.choose_spec).choose_spec
  · rename_i h
    exact (h ⟨z,P.mem_region.mpr hx⟩).elim

theorem part_none {x : α} (hx : H.tag (P.vertex x) = none) : P.part x = {x} := by
  unfold part
  split
  · rename_i h
    have hh := P.mem_region.mp h.choose_spec
    rw [hx] at hh
    cases hh
  · rfl

theorem part_mem (x : α) : x ∈ P.part x := by
  cases hx : H.tag (P.vertex x) with
  | none => rw [P.part_none hx]; exact mem_singleton_self _
  | some z => exact (P.part_some hx).2

theorem part_same {x y : α} (hy : y ∈ P.part x) : P.part y = P.part x := by
  cases hx : H.tag (P.vertex x) with
  | none =>
    rw [P.part_none hx,mem_singleton] at hy
    rw [hy]
  | some z =>
    have ha := P.part_some hx
    have hb := P.part_some (P.mem_region.mp ((P.forest z).sub _ ha.1 hy))
    by_contra hn
    exact disjoint_left.mp ((P.forest z).disjoint P.pseudo (s.nn _) hb.1 ha.1 hn) hb.2 hy

theorem part_tag {x y : α} (hy : y ∈ P.part x) : H.tag (P.vertex y) = H.tag (P.vertex x) := by
  cases hx : H.tag (P.vertex x) with
  | none =>
    rw [P.part_none hx,mem_singleton] at hy
    rw [hy,hx]
  | some z => exact P.mem_region.mp ((P.forest z).sub _ (P.part_some hx).1 hy)

theorem part_score {x y : α} (hy : y ∈ P.part x) :
    H.score (P.vertex y) = H.score (P.vertex x) := by
  cases hx : H.tag (P.vertex x) with
  | none =>
    rw [P.part_none hx,mem_singleton] at hy
    rw [hy]
  | some z => rw [(H.tag_position hx).1,(H.tag_position ((P.part_tag hy).trans hx)).1]

abbrev Index := ↥(univ.image P.part)

def atom (x : α) : P.Index := ⟨P.part x,mem_image_of_mem _ (mem_univ _)⟩

def members (i : P.Index) := i.val

theorem exists_label (i : P.Index) : ∃ x, P.part x = P.members i := by
  obtain ⟨x,_,h⟩ := mem_image.mp i.property
  exact ⟨x,h⟩

theorem has (i : P.Index) : (P.members i).Nonempty := by
  obtain ⟨x,hx⟩ := P.exists_label i
  rw [← hx]
  exact ⟨x,P.part_mem x⟩

def leader (i : P.Index) : α :=
  (exists_min_image (P.members i) (fun x => H.priority (P.vertex x)) (P.has i)).choose

theorem inside (i : P.Index) : P.leader i ∈ P.members i :=
  (exists_min_image (P.members i) (fun x => H.priority (P.vertex x)) (P.has i)).choose_spec.1

theorem mem_atom {x : α} {i : P.Index} : x ∈ P.members i ↔ P.atom x = i := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := P.exists_label i
    rw [← hy] at hx
    exact Subtype.ext ((P.part_same hx).trans hy)
  · rintro rfl
    exact P.part_mem _

theorem leader_part (i : P.Index) : P.part (P.leader i) = P.members i :=
  congrArg Subtype.val (P.mem_atom.mp (P.inside i))

theorem members_disjoint (i j : P.Index) (h : i ≠ j) : Disjoint (P.members i) (P.members j) :=
  disjoint_left.mpr fun _ ha hb => h ((P.mem_atom.mp ha).symm.trans (P.mem_atom.mp hb))

theorem leader_injective : Function.Injective P.leader := by
  intro i j h
  exact (P.mem_atom.mp (P.inside i)).symm.trans
    ((congrArg P.atom h).trans (P.mem_atom.mp (P.inside j)))

def mark (i : P.Index) := P.vertex (P.leader i)

theorem member_tag {x : α} {i : P.Index} (hx : x ∈ P.members i) :
    H.tag (P.vertex x) = H.tag (P.mark i) :=
  P.part_tag ((P.leader_part i).symm ▸ hx : x ∈ P.part (P.leader i))

theorem member_score {x : α} {i : P.Index} (hx : x ∈ P.members i) :
    H.score (P.vertex x) = H.score (P.mark i) :=
  P.part_score ((P.leader_part i).symm ▸ hx : x ∈ P.part (P.leader i))

theorem member_angle {x : α} {i : P.Index} (hx : x ∈ P.members i) :
    H.q (P.vertex x) = H.q (P.mark i) := congrArg H.rounding.toReal (P.member_score hx)

theorem marked_some {z : σ} {i : P.Index} (hi : H.tag (P.mark i) = some z) :
    P.members i ∈ (P.forest z).parts := by
  rw [← P.leader_part]
  exact (P.part_some hi).1

theorem marked_none {i : P.Index} (hi : H.tag (P.mark i) = none) :
    P.members i = {P.leader i} := by
  rw [← P.leader_part]
  exact P.part_none hi

theorem tree {z : σ} {i : P.Index} (hi : H.tag (P.mark i) = some z) :
    Nonempty (Tree P.distance (s.p (-31680000)) (P.members i)) :=
  ⟨(P.forest z).tree _ (P.marked_some hi)⟩

theorem cross {z : σ} {i j : P.Index} (hi : H.tag (P.mark i) = some z)
    (hj : H.tag (P.mark j) = some z) (hne : i ≠ j)
    {x y : α} (hx : x ∈ P.members i) (hy : y ∈ P.members j) :
    s.p (-31680000) < H.birth.d (P.vertex x) (P.vertex y) :=
  (P.forest z).apart _ (P.marked_some hi) _ (P.marked_some hj)
    (fun h => hne (Subtype.ext h)) x hx y hy

theorem diameter {z : σ} {i : P.Index} (hi : H.tag (P.mark i) = some z)
    {x y : α} (hx : x ∈ P.members i) (hy : y ∈ P.members i) :
    H.birth.d (P.vertex x) (P.vertex y) ≤ s.p (-31648000) := by
  have hh := (P.forest z).diameter (s.nn _) (P.region_bound z) (P.marked_some hi) hx hy
  rw [s.mul] at hh
  exact hh

end Active
end
end SFM.CenterUpdate.Current

