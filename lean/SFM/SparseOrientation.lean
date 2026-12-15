module
public import SFM.SparseLive

/-!
# The two orientations of a sparse family

The moving lists and the opposite lists may have different tile
structures. In either direction it suffices that the lists enumerate
the indicated strips without repetition and the settings contain all
the requested placements. Their two mass identities and separation
follow from the same physical masks.
-/

@[expose] public section
namespace SFM.Sparse
open Finset Slab Competitor Interleave LiveProgress PressureAssembly
noncomputable section

variable {α ι W γ : Type*} [Fintype α] [Fintype W]

theorem tile_limit (L : Side α ι W γ) {N : ℕ} (hn : Fintype.card α ≤ N) (i : γ) :
    L.size i + 1 ≤ N := by
  have hc := Fintype.card_le_of_injective _ (L.injective i)
  rw [Fintype.card_fin] at hc
  exact hc.trans hn

variable {σ β Ω : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι]
  [Fintype σ] [LinearOrder β] {D : Layout α ι σ} {ord : α ↪ β}
  {t : Slab.Scale ι} {A : Frame D ord t Ω}

omit [Fintype σ] in
theorem ordered_atoms {l : List ι} (hl : l.Nodup) :
    l.Pairwise (fun i j => Disjoint (D.A i) (D.A j)) :=
  hl.pairwise_of_forall_ne fun i _ j _ => (partition_of_perm D (.refl _)).separate i j

namespace Parity.Plan

variable {K m k : ℕ} {R : ℕ → ℝ} {h : ℕ → ℕ} {U : Finset ι} {φ : ℕ → ι → ℝ}
  {ζ δ : ℝ} {P : Plan D.q φ K m h R ζ U δ k}
  {Q : P.Decision A.ν.support (oracle A)} {i : Families K}
  {η : Type*} {L : Side α ι (Rows m) γ} {V : Side α ι (Rows m) η}
  {N : ℕ} {g : ℝ}

/-- The two lists of actual tiles before the tapes are drawn. -/
structure Sides (A : Frame D ord t Ω) (Q : P.Decision A.ν.support (oracle A))
    (i : Families K) (L : Side α ι (Rows m) γ) (V : Side α ι (Rows m) η) (g : ℝ) : Prop where
  anchors : RestrictionAudit.Anchored L D.leader
  left : ∀ j z, (L.atoms z j).toFinset = moving A Q i j
  right : ∀ j z, (V.atoms z j).toFinset = fixed A Q i j
  nodupL : ∀ z j, (L.atoms z j).Nodup
  nodupR : ∀ z j, (V.atoms z j).Nodup
  groupsL : ∀ j, ((L.groups j).length : ℝ) ≤ g
  groupsR : ∀ j, ((V.groups j).length : ℝ) ≤ g

namespace Sides

variable (sides : Sides A Q i L V g)
include sides

theorem strip_masks :
    Masks L V D.leader D.q (φ i.1) (lower A Q i) (upper A Q i) :=
  masks A Q i L V sides.anchors sides.left sides.right

variable {I : Type*} {J : I → Type*} {S : ∀ j, A.Setting (J j)}

theorem left_orientation (hn : Fintype.card α ≤ N) (hg : g ≤ N) (z : V.Draw)
    (hp : ∀ π (left right : Rows m → List (List ι)),
      (∀ j, left j ++ right j = L.order π j) →
        Nonempty ((windows A Q i).Placement S (V.atoms z) left right)) :
    (windows A Q i).Orientation S (V.atoms z) L N g where
  opposite j := ordered_atoms (sides.nodupR z j)
  moving j π := ordered_atoms (sides.nodupL π j)
  separate j π := separate A Q i j (sides.left j π) (sides.right j z)
  measured j o _ π := measured A Q i j o (sides.left j π) (sides.right j z)
  size := tile_limit L hn
  groups := sides.groupsL
  count j := Nat.cast_le.mp ((sides.groupsL j).trans hg)
  placements := hp

theorem right_orientation (hn : Fintype.card α ≤ N) (hg : g ≤ N) (z : L.Draw)
    (hp : ∀ π (left right : Rows m → List (List ι)),
      (∀ j, left j ++ right j = V.order π j) →
        Nonempty ((windows A Q i).Placement S (L.atoms z) left right)) :
    (windows A Q i).Orientation S (L.atoms z) V N g where
  opposite j := ordered_atoms (sides.nodupL z j)
  moving j π := ordered_atoms (sides.nodupR π j)
  separate j π := (separate A Q i j (sides.left j z) (sides.right j π)).symm
  measured j o _ π := (measured A Q i j o (sides.left j z) (sides.right j π)).trans
    (mass_comm _ _ _ _)
  size := tile_limit V hn
  groups := sides.groupsR
  count j := Nat.cast_le.mp ((sides.groupsR j).trans hg)
  placements := hp

end Sides

end Parity.Plan
end
end SFM.Sparse
