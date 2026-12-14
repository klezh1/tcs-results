module

public import JRP.Common
public import Mathlib.Data.Fintype.BigOperators

/-!
Coordinates for the triple system. We permute the first h+8 **vertices**
by swapping the end blocks and reversing the chain. With this numbering
the incidence relation between the original vertices and the edges is
symmetric. The five final vertices belong to just one edge each.
-/

@[expose] public section
namespace Precision.Triple
open Finset

/-- The triples are listed in increasing order.  The first four edge
indices are the opening gadget, and the next h indices form the chain. -/
def triple (h i : ℕ) : ℕ × ℕ × ℕ :=
  if i = 0 then (h+3, h+4, h+5)
  else if i = 1 then (h+2, h+4, h+6)
  else if i = 2 then (h+4, h+7, h+8)
  else if i = 3 then (h+5, h+6, h+7)
  else if i = 4 then (h+1, h+3, h+9)
  else if i ≤ h+1 then (h+5-i, h+7-i, h+8-i)
  else if i = h+2 then (1, 5, 6)
  else if i = h+3 then (0, 4, 5)
  else if i = h+4 then (0, 1, 2)
  else if i = h+5 then (0, 3, h+10)
  else if i = h+6 then (1, 3, h+11)
  else (2, 3, h+12)

def raw (h i : ℕ) : Finset ℕ :=
  {(triple h i).1, (triple h i).2.1, (triple h i).2.2}

/-- Unordered hyperedges on a finite vertex type. -/
def edge (h : ℕ) (i : Fin (h+8)) : Finset (Fin (h+13)) :=
  univ.filter fun j => j.val ∈ raw h i.val

@[simp] theorem mem_edge {h : ℕ} {i : Fin (h+8)} {j : Fin (h+13)} :
    j ∈ edge h i ↔ j.val ∈ raw h i.val := by simp [edge]

def Shape (h i a b c : ℕ) : Prop :=
  (i = 0 ∧ a = h+3 ∧ b = h+4 ∧ c = h+5) ∨
  (i = 1 ∧ a = h+2 ∧ b = h+4 ∧ c = h+6) ∨
  (i = 2 ∧ a = h+4 ∧ b = h+7 ∧ c = h+8) ∨
  (i = 3 ∧ a = h+5 ∧ b = h+6 ∧ c = h+7) ∨
  (i = 4 ∧ a = h+1 ∧ b = h+3 ∧ c = h+9) ∨
  (5 ≤ i ∧ i ≤ h+1 ∧ a+i = h+5 ∧ b+i = h+7 ∧ c+i = h+8) ∨
  (i = h+2 ∧ a = 1 ∧ b = 5 ∧ c = 6) ∨
  (i = h+3 ∧ a = 0 ∧ b = 4 ∧ c = 5) ∨
  (i = h+4 ∧ a = 0 ∧ b = 1 ∧ c = 2) ∨
  (i = h+5 ∧ a = 0 ∧ b = 3 ∧ c = h+10) ∨
  (i = h+6 ∧ a = 1 ∧ b = 3 ∧ c = h+11) ∨
  (i = h+7 ∧ a = 2 ∧ b = 3 ∧ c = h+12)

variable {h i j a b c : ℕ}

theorem triple_shape (hi : i < h+8) :
    Shape h i (triple h i).1 (triple h i).2.1 (triple h i).2.2 := by
  unfold triple
  split_ifs <;> dsimp only <;> unfold Shape
  · left; omega
  · right; left; omega
  · iterate 2 right
    left
    omega
  · iterate 3 right
    left
    omega
  · iterate 4 right
    left
    omega
  · iterate 5 right
    left
    omega
  · iterate 6 right
    left
    omega
  · iterate 7 right
    left
    omega
  · iterate 8 right
    left
    omega
  · iterate 9 right
    left
    omega
  · iterate 10 right
    left
    omega
  · iterate 11 right
    omega

theorem Shape.ordered (s : Shape h i a b c) (hh : 6 ≤ h) :
    a < b ∧ b < c ∧ c < h+13 := by
  unfold Shape at s
  omega

theorem Shape.index (s : Shape h i a b c) (t : Shape h j a b c) (hh : 6 ≤ h) :
    i = j := by
  unfold Shape at s t
  omega

theorem raw_shape (hi : i < h+8) :
    ∃ a b c, raw h i = {a,b,c} ∧ Shape h i a b c :=
  ⟨_, _, _, rfl, triple_shape hi⟩

theorem raw_range (hh : 6 ≤ h) (hi : i < h+8) (hv : j ∈ raw h i) : j < h+13 := by
  obtain ⟨a,b,c,eq,s⟩ := raw_shape hi
  have ho := s.ordered hh
  rw [eq] at hv
  simp only [mem_insert, mem_singleton] at hv
  omega

theorem raw_card (hh : 6 ≤ h) (hi : i < h+8) : (raw h i).card = 3 := by
  obtain ⟨a,b,c,eq,s⟩ := raw_shape hi
  obtain ⟨hab,hbc,_⟩ := s.ordered hh
  simp [eq, hab.ne, hbc.ne, (hab.trans hbc).ne]

theorem raw_inj (hh : 6 ≤ h) (hi : i < h+8) (hj : j < h+8)
    (eq : raw h i = raw h j) : i = j := by
  obtain ⟨a,b,c,ei,s⟩ := raw_shape hi
  obtain ⟨d,e,f,ej,t⟩ := raw_shape hj
  have ho := s.ordered hh
  have hp := t.ordered hh
  rw [ei, ej] at eq
  have hm (k : ℕ) : (k = a ∨ k = b ∨ k = c) ↔ (k = d ∨ k = e ∨ k = f) := by
    simpa only [mem_insert, mem_singleton] using
      (show k ∈ ({a,b,c} : Finset ℕ) ↔ k ∈ ({d,e,f} : Finset ℕ) from eq ▸ Iff.rfl)
  have haa := (hm a).mp (by simp)
  have hdd := (hm d).mpr (by simp)
  have hcc := (hm c).mp (by simp)
  have hff := (hm f).mpr (by simp)
  have hbb := (hm b).mp (by simp)
  have ha : a = d := by omega
  have hc : c = f := by omega
  have hb : b = e := by omega
  subst d e f
  exact s.index t hh

theorem edge_image (hh : 6 ≤ h) (i : Fin (h+8)) :
    (edge h i).image Fin.val = raw h i.val := by
  ext j
  rw [mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact mem_edge.mp hv
  · intro hv
    exact ⟨⟨j, raw_range hh i.isLt hv⟩, mem_edge.mpr hv, rfl⟩

theorem edge_card (hh : 6 ≤ h) (i : Fin (h+8)) : (edge h i).card = 3 := by
  rw [← card_image_of_injective _ Fin.val_injective, edge_image hh]
  exact raw_card hh i.isLt

theorem edge_injective (hh : 6 ≤ h) : Function.Injective (edge h) := by
  intro i j hij
  apply Fin.ext
  apply raw_inj hh i.isLt j.isLt
  rw [← edge_image hh i, ← edge_image hh j, hij]

/-- The image explicitly counts distinct triples, ignoring the indexing. -/
theorem edge_count (hh : 6 ≤ h) :
    (univ.image (edge h)).card = h+8 := by
  rw [card_image_of_injective _ (edge_injective hh)]
  simp

end Precision.Triple
