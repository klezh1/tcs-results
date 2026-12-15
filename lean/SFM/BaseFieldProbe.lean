module

public import SFM.BaseFieldDeckCuts
public import SFM.LiveProgressCatalog
public import SFM.LiveProgressPrimary

/-!
# A primary rectangle from installed bands

The ordering inside either side is immaterial for the four measured
masks. The same two clock tapes therefore give both orientations of the
probe, with initial masses equal to the signed angular profile.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Slab SlabSlack LiveProgress PressureAssembly Interleave
open LiveProgress.Reset.Primary
open scoped Classical
noncomputable section

variable {α ι W : Type} [Fintype ι] [DecidableEq α] [DecidableEq ι]
    {B Z : W → Type} [∀ w, Fintype (B w)] [∀ w, DecidableEq (B w)]
    [∀ w, Fintype (Z w)] {R : ∀ w, Scene α ι (B w) (Z w)}
    {l : W → List ι} {T : ∀ w, (R w).Design (l w)} {q : ι → ℝ}
    {F : Field ι W} {rep : ι → α}

structure Align (F : Field ι W) (q : ι → ℝ) (R : ∀ w, Scene α ι (B w) (Z w))
    (l : W → List ι) : Prop where
  left : ∀ w i, (i ∈ l w ∧ (R w).label i ∈ (R w).F \ (R w).G) ↔ i ∈ F.left q w
  right : ∀ w i, (i ∈ l w ∧ (R w).label i ∈ (R w).G \ (R w).F) ↔ i ∈ F.right q w

namespace Deck

variable [Fintype W] (G : Deck T rep)

theorem left_set (hf : Align F q R l) (π : G.left.side.Draw) (w : W) :
    (G.left.side.atoms π w).toFinset = F.left q w := by
  ext i
  rw [List.mem_toFinset,G.left_mem,hf.left]

theorem right_set (hf : Align F q R l) (σ : G.right.side.Draw) (w : W) :
    (G.right.side.atoms σ w).toFinset = F.right q w := by
  ext i
  rw [List.mem_toFinset,G.right_mem,hf.right]

variable {σ β Ω : Type} [Fintype α] [Fintype σ] [LinearOrder β]
    {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι} (V : Frame D r t Ω)

omit [Fintype σ] in
theorem separate (π : G.left.side.Draw) (τ : G.right.side.Draw) (w : W) :
    Disjoint (cover D.A (G.left.side.atoms π w)) (cover D.A (G.right.side.atoms τ w)) := by
  apply disjoint_cover
  intro i hi j hj
  exact (Competitor.partition_of_perm D (.refl _)).separate i j
    (fun he => G.disjoint π τ w hi (he.symm ▸ hj))

theorem mass (hf : Align F D.q R l) (π : G.left.side.Draw)
    (τ : G.right.side.Draw) (w : W) (o : Ω) :
    (F.windows V).mass w o = Interleave.mass (V.V o).f ((F.windows V).pre w)
      (cover D.A (G.left.side.atoms π w)) (cover D.A (G.right.side.atoms τ w)) := by
  rw [Sparse.cover_set,Sparse.cover_set,G.left_set hf,G.right_set hf]
  change Folds.gap (Competitor.table D.A (V.V o).f) _ _ = _
  rw [Folds.gap_mass,Sparse.table_mass]
  rfl

variable [DecidableEq W]

theorem layout {I : Type} {f : I → V.Card} {h : V.Positive} {N : ℕ} {g : ℝ}
    (hf : Align F D.q R l) (hl : ∀ w, (l w).Nodup)
    (hk : ∀ w, ((R w).keys.length : ℝ) ≤ g) (hg : g ≤ N) (hn : Fintype.card α ≤ N)
    (hc : (F.windows V).Listed G.left.side G.right.side f) (M : ∀ i, (f i).Entry)
    (hv : ∀ o, 0 < ((F.windows V).tables h).volume o) :
    (F.windows V).ProbeLayout h (Frame.Card.settings M) G.left.side G.right.side N g := by
  have ha (w : W) : ((G.left.side.groups w).length : ℝ) ≤ g :=
    (Nat.cast_le.mpr (G.groupsL w)).trans (hk w)
  have hb (w : W) : ((G.right.side.groups w).length : ℝ) ≤ g :=
    (Nat.cast_le.mpr (G.groupsR w)).trans (hk w)
  refine ⟨?_,?_,G.nodupL hl,G.nodupR hl,hv⟩
  · intro τ
    exact ⟨fun w => Sparse.ordered_atoms (G.nodupR hl τ w),
      fun w π => Sparse.ordered_atoms (G.nodupL hl π w),
      fun w π => G.separate π τ w,fun w o _ π => G.mass V hf π τ w o,
      Sparse.tile_limit _ hn,ha,fun w => Nat.cast_le.mp ((ha w).trans hg),hc.left M τ⟩
  · intro π
    exact ⟨fun w => Sparse.ordered_atoms (G.nodupL hl π w),
      fun w τ => Sparse.ordered_atoms (G.nodupR hl τ w),
      fun w τ => (G.separate π τ w).symm,fun w o _ τ =>
        (G.mass V hf π τ w o).trans (mass_comm _ _ _ _),
      Sparse.tile_limit _ hn,hb,fun w => Nat.cast_le.mp ((hb w).trans hg),hc.right M π⟩

end Deck
end
end SFM.BaseField
