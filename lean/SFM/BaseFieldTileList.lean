module

public import SFM.BaseFieldGroup

/-!
# Occupied signature slots in a nonempty run

The slot type has size k + 1 as required by the permutation clock.
It contains exactly the observed signatures. Each tile is the
original list filtered by that slot, so its interior order is fixed.
-/

@[expose] public section
noncomputable section
namespace SFM.BaseField
open Finset PriceTransport SFM.PriceTransport.Path PermutationClock
open scoped Classical

variable {ι : Type} {J : Type*} {l : List ι}

structure TileList (l : List ι) where
  size : ℕ
  tile : ι → Fin (size+1)
  occupied : ∀ j, ∃ i ∈ l, tile i = j

namespace TileList

def Compatible (T : TileList l) (key : ι → J) :=
  ∀ i ∈ l, ∀ j ∈ l, T.tile i = T.tile j ↔ key i = key j

theorem of_key (key : ι → J) (hl : l ≠ []) : ∃ T : TileList l, T.Compatible key := by
  let E := l.toFinset.image key
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hl
  have hE (i : ι) (hi : i ∈ l) : key i ∈ E :=
    mem_image_of_mem _ (List.mem_toFinset.mpr hi)
  have hp : 0 < E.card := card_pos.mpr ⟨_,hE x hx⟩
  let k := E.card - 1
  have hc : Fintype.card E = k+1 := by rw [Fintype.card_coe]; unfold k; omega
  let e := Fintype.equivFinOfCardEq hc
  let tile (i : ι) := if h : key i ∈ E then e ⟨key i,h⟩ else 0
  have he (i : ι) (hi : i ∈ l) : tile i = e ⟨key i,hE i hi⟩ := by
    simp only [tile,dite_eq_left (hE i hi)]
  have ho (j : Fin (k+1)) : ∃ i ∈ l, tile i = j := by
    obtain ⟨i,hi,heq⟩ := mem_image.mp (e.symm j).property
    have hi' := List.mem_toFinset.mp hi
    exact ⟨i,hi',(he i hi').trans ((congrArg e (Subtype.ext heq)).trans (e.apply_symm_apply j))⟩
  refine ⟨⟨k,tile,ho⟩,?_⟩
  intro i hi j hj
  change tile i = tile j ↔ _
  rw [he i hi,he j hj,e.injective.eq_iff,Subtype.mk.injEq]

variable (T : TileList l)

def slots := fiber T.tile l

def atoms (π : Order (T.size+1)) := (tiles T.slots π).flatten

theorem size_le : T.size+1 ≤ l.length := by
  have he : l.toFinset.image T.tile = univ := by
    apply eq_univ_of_forall
    intro j
    obtain ⟨x,hx,rfl⟩ := T.occupied j
    exact mem_image_of_mem _ (List.mem_toFinset.mpr hx)
  rw [← Fintype.card_fin (T.size+1),← card_univ,← he]
  exact card_image_le.trans (List.toFinset_card_le _)

@[simp] theorem mem_slot (j : Fin (T.size+1)) (x : ι) :
    x ∈ T.slots j ↔ x ∈ l ∧ T.tile x = j := by simp [slots,fiber]

theorem nonempty (j : Fin (T.size+1)) : T.slots j ≠ [] := by
  obtain ⟨x,hx,h⟩ := T.occupied j
  exact List.ne_nil_of_mem ((T.mem_slot j x).mpr ⟨hx,h⟩)

theorem within_tile (π : Order (T.size+1)) : Within T.tile l (T.atoms π) :=
  permuted_tiles T.tile l (Equiv.refl _) π

theorem perm (π : Order (T.size+1)) : l.Perm (T.atoms π) := (T.within_tile π).perm

theorem within_key [DecidableEq J] {key : ι → J} (h : T.Compatible key)
    (π : Order (T.size+1)) : Within key l (T.atoms π) :=
  (T.within_tile π).relabel h

theorem same_key {key : ι → J} (h : T.Compatible key) {j : Fin (T.size+1)} {x y : ι}
    (hx : x ∈ T.slots j) (hy : y ∈ T.slots j) : key x = key y := by
  obtain ⟨hx,hx'⟩ := (T.mem_slot j _).mp hx
  obtain ⟨hy,hy'⟩ := (T.mem_slot j _).mp hy
  exact (h _ hx _ hy).mp (hx'.trans hy'.symm)

theorem distinct {i j : Fin (T.size+1)} {x : ι} (hx : x ∈ T.slots i) (hy : x ∈ T.slots j) :
    i = j := ((T.mem_slot _ _).mp hx).2.symm.trans ((T.mem_slot _ _).mp hy).2

theorem diameter {α B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {ρ : Scene α ι B Z} (h : T.Compatible ρ.tileKey) {j : Fin (T.size+1)} {x y : ι}
    (hx : x ∈ T.slots j) (hy : y ∈ T.slots j) : ρ.cost x y ≤ ρ.C * ρ.u :=
  ρ.tracks.tile (zero_le_one.trans ρ.one) ρ.separates _ _ (T.same_key h hx hy)

end TileList
end SFM.BaseField
end

