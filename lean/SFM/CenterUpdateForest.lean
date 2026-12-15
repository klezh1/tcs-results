module

public import SFM.CenterUpdateLeader
public import SFM.FilterChoice

/-!
# A concrete forest for the initial exclusion test

Each slab uses the union of the trees of its components, relabelled
on the original ground. No long edges from a vertex directly to its
representative are introduced. Agreement on these short edges suffices
for agreement everywhere in each component.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current.Active
open Finset Slab Interleave FilterTail Movement
open scoped Classical
noncomputable section

variable {V Ω σ κ α L : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Budget.Scale}
    {H : Current s V Ω σ κ} [Fintype α] [DecidableEq α] (P : H.Active α)
    (name : α → L)

def forestEdges (z : H.Survivor) :=
  ((P.layout.atoms z).toFinset.biUnion P.edges).image (Prod.map name name)

theorem forest_size (z : H.Survivor) : (P.forestEdges name z).card ≤ slabSize s := by
  have he : (P.layout.atoms z).toFinset.biUnion P.members = P.layout.region z := by
    ext x
    simp only [Layout.region,mem_biUnion,List.mem_toFinset,mem_cover_iff]
    rfl
  have hd : Set.PairwiseDisjoint (↑(P.layout.atoms z).toFinset) P.members :=
    fun i _ j _ hne => P.members_disjoint i j hne
  refine card_image_le.trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ i ∈ (P.layout.atoms z).toFinset, (P.members i).card :=
      sum_le_sum fun i _ => Nat.le_of_succ_le (P.atomTree i).count
    _ = (P.layout.region z).card := by rw [← he,card_biUnion hd]
    _ ≤ slabSize s := by rw [P.layout_region]; exact Nat.cast_le.mp ((P.region_bound z).trans (Nat.le_ceil _))

theorem forest_agrees (z : H.Survivor) (a : L → Bool)
    (ha : ∀ e ∈ P.forestEdges name z, a e.1 = a e.2)
    {x : α} (hx : x ∈ P.layout.region z) :
    a (name x) = a (name (P.layout.rep x)) := by
  let i := P.atom x
  have hi : i ∈ P.layout.atoms z := P.atom_here hx
  have he (e : α × α) (he : e ∈ P.edges i) : a (name e.1) = a (name e.2) :=
    ha _ (mem_image_of_mem _ (mem_biUnion.mpr ⟨i,List.mem_toFinset.mpr hi,he⟩))
  let U := (P.members i).filter fun y => a (name x) = a (name y)
  have hu : x ∈ U := mem_filter.mpr ⟨P.mem_atom.mpr rfl,rfl⟩
  suffices hh : U = P.members i from
    (mem_filter.mp (hh.symm ▸ P.inside i : P.leader i ∈ U)).2
  by_contra hn
  obtain ⟨e,h₁,h₂⟩ := (P.atomTree i).spans U (filter_subset _ _) ⟨x,hu⟩ hn
  obtain ⟨hf,hs,_⟩ := (P.atomTree i).edges _ h₁
  rcases h₂ with h | h
  · exact (mem_sdiff.mp h.2).2 (mem_filter.mpr ⟨hs,(mem_filter.mp h.1).2.trans (he e h₁)⟩)
  · exact (mem_sdiff.mp h.2).2
      (mem_filter.mpr ⟨hf,(mem_filter.mp h.1).2.trans (he e h₁).symm⟩)

theorem forest_cap (v : Visit V Ω) (hf : H.birth.Fresh v (s.p (-4)))
    (X : L → Ω → Bool) (hx : ∀ x, X (name x) = v.X (P.vertex x))
    (z : H.Survivor) (e : L × L) (he : e ∈ P.forestEdges name z) :
    Movement.gap (fun _ => True) (X e.1) (X e.2) v.law.p ≤ edgeCap s := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
  change Movement.gap _ (X (name u.1)) (X (name u.2)) _ ≤ _
  rw [hx,hx]
  change v.d (P.vertex u.1) (P.vertex u.2) ≤ _
  have hd := (P.edge_birth i u hi).2.2
  have hp := mul_le_mul_of_nonneg_left hd (s.nn (-4))
  have hq := mul_le_mul_of_nonneg_right (xi_small s) (s.nn (-31680000))
  unfold edgeCap
  linarith only [hd,hp,hq,(abs_le.mp (hf (P.vertex u.1) (P.vertex u.2))).2]

end
end SFM.CenterUpdate.Current.Active
