module

public import SFM.SlabLocalCorners
public import SFM.Competitor

/-!
# Symmetric cut widths on whole atoms

A tape may mark any subset of the current labels. Only the marks of
atom representatives are read. This gives a submodular table on one
common tape space for every slab, including slabs with no atoms.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Slab Interleave RestrictionAudit Competitor
open scoped Classical
noncomputable section

variable {γ α ι σ : Type*} [Fintype γ] [Fintype α] [Fintype ι]
  [DecidableEq α] [DecidableEq ι] (ρ : Labels γ α) (D : Layout α ι σ) (z : σ)

def side (Y : Finset α) := (D.region z).filter (fun i => D.rep i ∈ Y)

@[simp] theorem mem_side {Y : Finset α} {i : α} :
    i ∈ side D z Y ↔ i ∈ D.region z ∧ D.rep i ∈ Y := mem_filter

theorem sides (Y : Finset α) : Cut D.A (D.atoms z) (side D z Y) (side D z Yᶜ) := by
  constructor
  · change _ = D.region z
    ext x
    simp only [mem_union,mem_side,mem_compl]
    tauto
  · exact disjoint_left.mpr fun _ hx hy =>
      (mem_compl.mp ((mem_side D z).mp hy).2) ((mem_side D z).mp hx).2
  · intro i hi
    have hx : ∀ x ∈ D.A i, x ∈ D.region z := fun _ h => atom_subset_cover D.A hi h
    by_cases h : D.leader i ∈ Y
    · exact .inl fun x h' => (mem_side D z).mpr ⟨hx x h',by rw [D.same i x h']; exact h⟩
    · exact .inr fun x h' => (mem_side D z).mpr ⟨hx x h',by rw [D.same i x h']; exact mem_compl.mpr h⟩

theorem realize_cut {S T : Finset α} (h : Cut D.A (D.atoms z) S T) :
    side D z S = S ∧ side D z Sᶜ = T := by
  have eq : S ∪ T = D.region z := h.whole
  have rep (x : α) (hx : x ∈ D.region z) : D.rep x ∈ S ↔ x ∈ S := by
    obtain ⟨i,hi,ho⟩ := (mem_cover_iff D.A (D.atoms z) x).mp hx
    rw [D.same i x ho]
    rcases h.atoms i hi with hs|ht
    · exact iff_of_true (hs (D.inside i)) (hs ho)
    · exact iff_of_false (fun hh => disjoint_left.mp h.disjoint hh (ht (D.inside i)))
        (fun hh => disjoint_left.mp h.disjoint hh (ht ho))
  constructor
  · ext x
    rw [mem_side]
    exact ⟨fun a => (rep x a.1).mp a.2,fun a => by
      have hx : x ∈ D.region z := eq ▸ mem_union_left T a
      exact ⟨hx,(rep x hx).mpr a⟩⟩
  · ext x
    rw [mem_side,mem_compl]
    exact ⟨fun a => (mem_union.mp (eq.symm ▸ a.1)).resolve_left
      (fun u => a.2 ((rep x a.1).mpr u)),fun a => by
      have hx : x ∈ D.region z := eq ▸ mem_union_right S a
      exact ⟨hx,fun u => disjoint_left.mp h.disjoint ((rep x hx).mp u) a⟩⟩

def mask : Labels α α := fun i =>
  if i ∈ D.start z then .inl true else
  if i ∈ D.region z then .inr (D.rep i) else .inl false

theorem mask_expand (Y : Finset α) :
    expand (mask D z) Y = D.start z ∪ side D z Y := by
  ext i
  by_cases h : i ∈ D.start z <;> by_cases h' : i ∈ D.region z <;>
    simp [mask,h,h',selected]

def address (Y : Finset α) := expand ρ (D.start z ∪ side D z Y)

def slabTable (f : Finset γ → ℝ) :=
  RestrictionAudit.table (compose ρ (mask D z)) f

theorem address_eq (Y : Finset α) :
    expand (compose ρ (mask D z)) Y = address ρ D z Y := by
  rw [expand_compose,mask_expand,address]

theorem lower_address : address ρ D z ∅ = expand ρ (D.start z) := by
  simp [address,side]

theorem upper_address : address ρ D z univ = expand ρ (D.start z ∪ D.region z) := by
  simp [address,side]

theorem mask_width (f : Finset γ → ℝ) (Y : Finset α) :
    cutWidth (slabTable ρ D z f) Y =
      mass (RestrictionAudit.table ρ f) (D.start z) (side D z Y) (side D z Yᶜ) := by
  rw [cut_mass ρ D f (sides D z Y)]
  simp only [cutWidth,slabTable,RestrictionAudit.table,address_eq,lower_address,upper_address]
  unfold address
  ring

theorem mask_upper (f : Finset γ → ℝ) (Y : Finset α)
    (h : ∀ X, cutWidth (slabTable ρ D z f) X ≤ 4 * cutWidth (slabTable ρ D z f) Y) :
    WidthLe D.A (RestrictionAudit.table ρ f) (D.start z) (D.atoms z)
      (4 * cutWidth (slabTable ρ D z f) Y) := by
  intro S T ht
  obtain ⟨h₁,h₂⟩ := realize_cut D z ht
  have hm := h S
  rw [mask_width ρ D z f S,h₁,h₂] at hm
  exact hm

end
end SFM.SlabLocal
