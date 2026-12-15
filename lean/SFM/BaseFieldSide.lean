module

public import SFM.BaseFieldTileList
public import SFM.BaseFieldMode

/-!
# Public permutation tapes on occupied signatures

Each window has an ordered finite list of groups. Atom labels are
disjoint across groups. A tile's first atom provides its anchor.
The resulting tape orders the groups as given and preserves exactly
the subsequence of each signature within each group.
-/

@[expose] public section
noncomputable section
namespace SFM.BaseField
open Finset PressureAssembly RestrictionAudit PermutationClock PriceTransport.Path
open scoped Classical

variable {α ι W : Type} {n : W → ℕ} {L : (k : W) → Fin (n k) → List ι} {rep : ι → α}

/-- Index a group by its position within a window. -/
abbrev Position (n : W → ℕ) := Σ k, Fin (n k)

structure Tray (L : (k : W) → Fin (n k) → List ι) (rep : ι → α) where
  default : α
  slot : ∀ k i, TileList (L k i)
  separate : ∀ g h : Position n, ∀ x ∈ L g.1 g.2, x ∈ L h.1 h.2 → g = h
  injective : ∀ k i, ∀ x ∈ L k i, ∀ y ∈ L k i, rep x = rep y → x = y

namespace Tray

def groups (n : W → ℕ) (k : W) : List (Position n) := List.ofFn fun i ↦ ⟨k,i⟩

theorem grouped [Fintype W] (n : W → ℕ) : ListsGroups univ Sigma.fst (groups n) := by
  refine ⟨fun _ ↦ mem_univ _,?_⟩
  intro k _
  refine ⟨List.nodup_ofFn.mpr ?_,?_⟩
  · intro i j he
    cases he
    rfl
  · rintro ⟨u,j⟩
    rw [groups,List.mem_ofFn]
    constructor
    · rintro ⟨i,he⟩
      exact congrArg Sigma.fst he.symm
    · intro he
      change u = k at he
      subst u
      exact ⟨j,rfl⟩

variable (T : Tray L rep)

def anchor (w : List ι) := if hw : w ≠ [] then rep (w.head hw) else T.default

def point (x : ι) :=
  if hx : ∃ g : Position n, x ∈ L g.1 g.2 then
    let s := T.slot hx.choose.1 hx.choose.2
    T.anchor (s.slots (s.tile x))
  else rep x

theorem at_point (k : W) (i : Fin (n k)) (j : Fin ((T.slot k i).size + 1))
    {x : ι} (hx : x ∈ (T.slot k i).slots j) :
    T.point x = T.anchor ((T.slot k i).slots j) := by
  obtain ⟨hx,hj⟩ := ((T.slot k i).mem_slot _ _).mp hx
  have he : ∃ g : Position n, x ∈ L g.1 g.2 := ⟨⟨k,i⟩,hx⟩
  have hg : he.choose = ⟨k,i⟩ := T.separate _ _ x he.choose_spec hx
  rw [point,dite_eq_left he]
  refine (congrArg (fun g : Position n ↦ T.anchor
    ((T.slot g.1 g.2).slots ((T.slot g.1 g.2).tile x))) hg).trans ?_
  exact congrArg (fun t ↦ T.anchor ((T.slot k i).slots t)) hj

theorem chosen (k : W) (i : Fin (n k)) (j : Fin ((T.slot k i).size + 1)) :
    ∃ x ∈ (T.slot k i).slots j, T.anchor ((T.slot k i).slots j) = rep x := by
  have hn := (T.slot k i).nonempty j
  exact ⟨_,List.head_mem hn,dite_eq_left hn⟩

theorem distinct (k : W) (i : Fin (n k)) :
    Function.Injective fun j ↦ T.anchor ((T.slot k i).slots j) := by
  intro j j' hj
  obtain ⟨x,hx,h⟩ := T.chosen k i j
  obtain ⟨y,hy,h'⟩ := T.chosen k i j'
  have he := T.injective k i x (((T.slot k i).mem_slot _ _).mp hx).1 y
    (((T.slot k i).mem_slot _ _).mp hy).1 (h.symm.trans (hj.trans h'))
  subst y
  exact (T.slot k i).distinct hx hy

variable [Fintype W]

/-- The public tape, with one permutation for each group. -/
def side : Side α ι W (Position n) where
  size g := (T.slot g.1 g.2).size
  tilesOf g := (T.slot g.1 g.2).slots
  window := Sigma.fst
  groups := groups n
  grouped := grouped n
  anchor := T.anchor
  point := T.point
  consistent := by
    intro k π w hw x hx
    obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
    exact T.at_point g.1 g.2 (π g j) hx
  injective g := T.distinct g.1 g.2

theorem anchored : Anchored T.side rep := fun i j ↦ T.chosen i.1 i.2 j

def permuted (π : T.side.Draw) (k : W) (i : Fin (n k)) :=
  (T.slot k i).atoms (π ⟨k,i⟩)

private theorem flat {γ : Type} (a : List γ) (F : γ → List (List ι)) :
    (a.flatMap F).flatten = (a.map (fun i ↦ (F i).flatten)).flatten := by
  induction a with
  | nil => rfl
  | cons i a h => simp only [List.flatMap_cons,List.flatten_append,List.map_cons,
      List.flatten_cons,h]

theorem atoms (π : T.side.Draw) (k : W) :
    T.side.atoms π k = rows (T.permuted π k) := by
  unfold Side.atoms Side.order schedule
  rw [flat]
  change ((groups n k).map _).flatten = _
  rw [groups,List.map_ofFn]
  rfl

theorem perm (π : T.side.Draw) (k : W) : (rows (L k)).Perm (T.side.atoms π k) := by
  rw [T.atoms]
  exact Panel.rows_perm fun i ↦ (T.slot k i).perm (π ⟨k,i⟩)

theorem within_key {J : Type*} [DecidableEq J] (π : T.side.Draw) (k : W)
    {key : ι → J} (h : ∀ i, (T.slot k i).Compatible key) (i : Fin (n k)) :
    Within key (L k i) (T.permuted π k i) :=
  (T.slot k i).within_key (h i) (π ⟨k,i⟩)

theorem tile_diameter {d : α → α → ℝ} {δ : ℝ}
    (h : ∀ k i j, ∀ x ∈ (T.slot k i).slots j, ∀ y ∈ (T.slot k i).slots j,
      d (rep x) (rep y) ≤ δ) : TileDiameter T.side rep d δ :=
  fun i j ↦ h i.1 i.2 j

end Tray
end SFM.BaseField
end
