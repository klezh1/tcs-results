module

public import SFM.BaseFieldDeck

/-!
# The masks, sizes and diameters of the clock sides
-/

@[expose] public section
namespace SFM.BaseField.Deck
open Finset Interleave PriceTransport Slots
open scoped Classical
noncomputable section

variable {α ι W : Type} {rep : ι → α} [Fintype W]
    {B Z : W → Type} [∀ w, Fintype (B w)] [∀ w, DecidableEq (B w)]
    [∀ w, Fintype (Z w)] [DecidableEq α] {R : ∀ w, Scene α ι (B w) (Z w)}
    {l : W → List ι} {T : ∀ w, (R w).Design (l w)} (D : Deck T rep)

theorem left_mem (π : D.left.side.Draw) (w : W) (x : ι) :
    x ∈ D.left.side.atoms π w ↔ x ∈ l w ∧ (R w).label x ∈ (R w).F \ (R w).G := by
  rw [← (D.left.perm π w).mem_iff,(T w).bands.first,Scene.band_left]

theorem right_mem (π : D.right.side.Draw) (w : W) (x : ι) :
    x ∈ D.right.side.atoms π w ↔ x ∈ l w ∧ (R w).label x ∈ (R w).G \ (R w).F := by
  rw [← (D.right.perm π w).mem_iff,(T w).bands.second,Scene.band_right]

theorem nodupL (hn : ∀ w, (l w).Nodup) (π : D.left.side.Draw) (w : W) :
    (D.left.side.atoms π w).Nodup := by
  apply (D.left.perm π w).nodup
  rw [(T w).bands.first]
  exact (((R w).sorted_perm _).nodup (hn w)).filter _

theorem nodupR (hn : ∀ w, (l w).Nodup) (π : D.right.side.Draw) (w : W) :
    (D.right.side.atoms π w).Nodup := by
  apply (D.right.perm π w).nodup
  rw [(T w).bands.second]
  exact (((R w).sorted_perm _).nodup (hn w)).filter _

theorem groupsL (w : W) :
    (D.left.side.groups w).length ≤ (R w).keys.length := by
  change (Tray.groups (fun u => (T u).bands.n) w).length ≤ _
  rw [Tray.groups,List.length_ofFn]
  exact (T w).bands.lcount

theorem groupsR (w : W) :
    (D.right.side.groups w).length ≤ (R w).keys.length := by
  change (Tray.groups (fun u => (T u).bands.m) w).length ≤ _
  rw [Tray.groups,List.length_ofFn]
  exact (T w).bands.rcount

theorem disjoint (π : D.left.side.Draw) (σ : D.right.side.Draw) (w : W) :
    List.Disjoint (D.left.side.atoms π w) (D.right.side.atoms σ w) := by
  intro x hx hy
  exact (mem_sdiff.mp ((D.left_mem π w x).mp hx).2).2
    (mem_sdiff.mp ((D.right_mem σ w x).mp hy).2).1

theorem left_key (g : Position (fun w => (T w).bands.n))
    (j : Fin (D.left.side.size g + 1)) {x y : ι}
    (hx : x ∈ D.left.side.tilesOf g j) (hy : y ∈ D.left.side.tilesOf g j) :
    (R g.1).tileKey x = (R g.1).tileKey y ∧ x ∈ l g.1 ∧ y ∈ l g.1 := by
  have hh (i : ι) (hi : i ∈ D.left.side.tilesOf g j) : i ∈ l g.1 := by
    have hm := rows_mem (L := (T g.1).bands.left) (i := g.2)
      (((D.left.slot g.1 g.2).mem_slot j i).mp hi).1
    rw [(T g.1).bands.first,Scene.band_left] at hm
    exact hm.1
  exact ⟨(D.left.slot g.1 g.2).same_key (D.first g.1 g.2) hx hy,hh _ hx,hh _ hy⟩

theorem right_key (g : Position (fun w => (T w).bands.m))
    (j : Fin (D.right.side.size g + 1)) {x y : ι}
    (hx : x ∈ D.right.side.tilesOf g j) (hy : y ∈ D.right.side.tilesOf g j) :
    (R g.1).tileKey x = (R g.1).tileKey y ∧ x ∈ l g.1 ∧ y ∈ l g.1 := by
  have hh (i : ι) (hi : i ∈ D.right.side.tilesOf g j) : i ∈ l g.1 := by
    have hm := rows_mem (L := (T g.1).bands.right) (i := g.2)
      (((D.right.slot g.1 g.2).mem_slot j i).mp hi).1
    rw [(T g.1).bands.second,Scene.band_right] at hm
    exact hm.1
  exact ⟨(D.right.slot g.1 g.2).same_key (D.second g.1 g.2) hx hy,hh _ hx,hh _ hy⟩

variable {d : α → α → ℝ} {δ : ℝ}

theorem left_tiles
    (hc : ∀ w, ∀ x ∈ l w, ∀ y ∈ l w, (R w).cost x y ≤ (R w).C * (R w).u →
      d (rep x) (rep y) ≤ δ) : TileDiameter D.left.side rep d δ := by
  intro g j x hx y hy
  obtain ⟨hk,hl,hr⟩ := D.left_key g j hx hy
  exact hc g.1 x hl y hr ((R g.1).tracks.tile (zero_le_one.trans (R g.1).one)
    (R g.1).separates _ _ hk)

theorem right_tiles
    (hc : ∀ w, ∀ x ∈ l w, ∀ y ∈ l w, (R w).cost x y ≤ (R w).C * (R w).u →
      d (rep x) (rep y) ≤ δ) : TileDiameter D.right.side rep d δ := by
  intro g j x hx y hy
  obtain ⟨hk,hl,hr⟩ := D.right_key g j hx hy
  exact hc g.1 x hl y hr ((R g.1).tracks.tile (zero_le_one.trans (R g.1).one)
    (R g.1).separates _ _ hk)

theorem opposite (ho : ∀ w, ∀ i ∈ l w, (R w).label i ∈ (R w).F \ (R w).G →
    ∀ j ∈ l w, (R w).label j ∈ (R w).G \ (R w).F → δ ≤ d (rep i) (rep j)) :
    RestrictionAudit.Opposite D.left.side D.right.side rep d δ := by
  intro w π σ i hi j hj
  obtain ⟨hx,ht⟩ := (D.left_mem π w i).mp hi
  obtain ⟨hy,hu⟩ := (D.right_mem σ w j).mp hj
  exact ho w i hx ht j hy hu

end
end SFM.BaseField.Deck
