module

public import SFM.SlabLocalAtomEquiv

/-!
# Physical addresses of corresponding atom families

The equality includes the fixed upper labels. It holds before evaluating
the oracle, so both the paid query and the normalization offset agree.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')
    (hZ : Z = Z') (hp : W.position = Y.position)

include J J' hp in
theorem expand_corresponds {S : Finset (Fin g.size)} {S' : Finset (Fin g'.size)}
    (he : ∀ {a : Fin m} {i : Fin g.size} {i' : Fin g'.size},
      g.labels a = .inr i → g'.labels a = .inr i' → (i ∈ S ↔ i' ∈ S')) :
    expand g.labels S = expand g'.labels S' := by
  ext a
  rw [mem_expand,mem_expand]
  cases h : g.labels a with
  | inl b =>
    rw [(pinned_same J J' hp a b).mp h]
    rfl
  | inr i =>
    cases h' : g'.labels a with
    | inl b => cases h.symm.trans ((pinned_same J J' hp a b).mpr h')
    | inr i' => exact he h h'

include J J' hp in
theorem expand_empty : expand g.labels ∅ = expand g'.labels ∅ :=
  expand_corresponds J J' hp (by simp)

theorem atomCover (U : Finset J.active.Index) (i : Fin g.size) :
    i ∈ U.biUnion J.active.layout.A ↔ J.active.atom i ∈ U := by
  have ht : ∀ j, i ∈ J.active.layout.A j ↔ J.active.atom i = j := fun _ => J.active.mem_atom
  simp [ht]

theorem expand_atomEquiv (U : Finset J.active.Index) :
    expand g.labels (U.biUnion J.active.layout.A) =
      expand g'.labels ((U.image (atomEquiv J J' hZ hp)).biUnion J'.active.layout.A) := by
  apply expand_corresponds J J' hp
  intro a i i' hi hi'
  rw [atomCover,atomCover,← apply_atomEquiv J J' hZ hp hi hi']
  constructor
  · exact mem_image_of_mem _
  · intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    exact (atomEquiv J J' hZ hp).injective he ▸ hj

theorem expand_physical {α : Type*} [Fintype α] (ρ : Labels α (Fin m))
    (U : Finset J.active.Index) :
    expand (compose ρ g.labels) (U.biUnion J.active.layout.A) =
      expand (compose ρ g'.labels) ((U.image (atomEquiv J J' hZ hp)).biUnion J'.active.layout.A) := by
  rw [expand_compose,expand_compose,expand_atomEquiv J J' hZ hp]

theorem table_atomEquiv {α : Type*} [Fintype α] (ρ : Labels α (Fin m)) (f : Finset α → ℝ)
    (U : Finset J.active.Index) :
    table (compose ρ g.labels) f (U.biUnion J.active.layout.A) =
      table (compose ρ g'.labels) f
        ((U.image (atomEquiv J J' hZ hp)).biUnion J'.active.layout.A) := by
  rw [table,table,expand_physical J J' hZ hp,expand_compose,expand_compose,
    expand_compose,expand_empty J J' hp]

end
end SFM.LiveProgress.Reset.Projection
