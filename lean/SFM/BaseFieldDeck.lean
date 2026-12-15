module

public import SFM.BaseFieldSide
public import SFM.BaseFieldBuild

/-!
# The two permutation clocks of a family of windows

Both clock sides use the actual nonempty runs of the installed order.
Their tiles are exactly the occupied signatures. A permutation of these
slots therefore preserves the interior order required by every pilot.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Interleave PriceTransport Slots
open scoped Classical
noncomputable section

variable {α ι W : Type} {n : ℕ} {rep : ι → α}

theorem rows_mem {L : Fin n → List ι} {i : Fin n} {x : ι} (h : x ∈ L i) :
    x ∈ rows L := by
  rw [Panel.rows_split L i]
  exact List.mem_append_right _ (List.mem_append_left _ h)

theorem rows_unique {L : Fin n → List ι} (hn : (rows L).Nodup) {i j : Fin n}
    {x : ι} (hi : x ∈ L i) (hj : x ∈ L j) : i = j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [rows,List.ofFn_succ,List.flatten_cons] at hn
    obtain ⟨_,ht,hs⟩ := List.nodup_append.mp hn
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · next j => exact (hs x hi x (rows_mem (L := fun a => L a.succ) (i := j) hj) rfl).elim
    · next i => exact (hs x hj x (rows_mem (L := fun a => L a.succ) (i := i) hi) rfl).elim
    · next i j => exact congrArg Fin.succ (ih (L := fun a => L a.succ) ht hi hj)

theorem Tray.make {n : W → ℕ} {L : (w : W) → Fin (n w) → List ι}
    {l : W → List ι} {J : W → Type} (key : (w : W) → ι → J w) (x : α)
    (hn : ∀ w, (rows (L w)).Nodup)
    (he : ∀ w i, L w i ≠ []) (hl : ∀ w, ∀ i ∈ rows (L w), i ∈ l w)
    (hd : ∀ w u, w ≠ u → List.Disjoint (l w) (l u)) (hr : Function.Injective rep) :
    ∃ T : Tray L rep, ∀ w i, (T.slot w i).Compatible (key w) := by
  choose slot hs using fun w i => TileList.of_key (key w) (he w i)
  refine ⟨⟨x,slot,?_,fun _ _ _ _ _ _ h => hr h⟩,hs⟩
  rintro ⟨w,i⟩ ⟨u,j⟩ y hi hj
  by_cases h : w = u
  · subst u
    exact congrArg (fun k => Sigma.mk w k) (rows_unique (hn w) hi hj)
  exact (hd w u h (hl w y (rows_mem hi)) (hl u y (rows_mem hj))).elim

variable {B Z : W → Type} [∀ w, Fintype (B w)] [∀ w, DecidableEq (B w)]
    [∀ w, Fintype (Z w)] [DecidableEq α] {R : ∀ w, Scene α ι (B w) (Z w)}
    {l : W → List ι} (T : ∀ w, (R w).Design (l w))

structure Deck (rep : ι → α) where
  left : Tray (fun w => (T w).bands.left) rep
  right : Tray (fun w => (T w).bands.right) rep
  first : ∀ w i, (left.slot w i).Compatible (R w).tileKey
  second : ∀ w i, (right.slot w i).Compatible (R w).tileKey

theorem make_deck (x : α) (hn : ∀ w, (l w).Nodup)
    (hd : ∀ w u, w ≠ u → List.Disjoint (l w) (l u)) (hr : Function.Injective rep) :
    Nonempty (Deck T rep) := by
  have hb (w : W) (c : ℕ) : ((R w).band (l w) c).Nodup :=
    (((R w).sorted_perm _).nodup (hn w)).filter _
  have hm (w : W) (c : ℕ) : ∀ i ∈ (R w).band (l w) c, i ∈ l w :=
    fun i hi => (((R w).band_mem _ _ _).mp hi).1
  obtain ⟨L,hL⟩ := Tray.make (L := fun w => (T w).bands.left) (fun w => (R w).tileKey) x
    (by intro w; rw [(T w).bands.first]; exact hb _ _)
    (fun w i => ((T w).bands.lkeys i).1)
    (by intro w; rw [(T w).bands.first]; exact hm _ _) hd hr
  obtain ⟨U,hU⟩ := Tray.make (L := fun w => (T w).bands.right) (fun w => (R w).tileKey) x
    (by intro w; rw [(T w).bands.second]; exact hb _ _)
    (fun w i => ((T w).bands.rkeys i).1)
    (by intro w; rw [(T w).bands.second]; exact hm _ _) hd hr
  exact ⟨⟨L,U,hL,hU⟩⟩

end
end SFM.BaseField
