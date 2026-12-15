module

public import SFM.CenterUpdateProjection
public import SFM.SlabLocalCorners

/-!
# The same whole-atom cuts after a restriction

Characterize a whole-atom cut by the absence of short edges crossing
it. One direction uses separation of the components. The other uses
their actual spanning trees. This characterization is unaffected by
renumbering the current ground.
-/

@[expose] public section
namespace SFM.CenterUpdate
open Finset Budget Interleave Slab RestrictionAudit
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Budget.Scale}
    {H : Current s V Ω σ κ} [Fintype α] [DecidableEq α]

namespace Current.Active
variable (P : H.Active α) {z : H.Survivor} {S T : Finset α}

def Closed (z : H.Survivor) (S : Finset α) :=
  ∀ x ∈ P.layout.region z, ∀ y ∈ P.layout.region z, P.distance x y ≤ s.p (-31680000) →
    (x ∈ S ↔ y ∈ S)

theorem component {x y : α} (hx : x ∈ P.layout.region z) (hy : y ∈ P.layout.region z)
    (h : P.distance x y ≤ s.p (-31680000)) : P.atom x = P.atom y := by
  have h₁ := P.mem_region.mp ((P.layout_region z) ▸ hx : x ∈ P.region z)
  have h₂ := P.mem_region.mp ((P.layout_region z) ▸ hy : y ∈ P.region z)
  have hx' : x ∈ P.members (P.atom x) := P.mem_atom.mpr rfl
  have hy' : y ∈ P.members (P.atom y) := P.mem_atom.mpr rfl
  by_contra hn
  exact not_lt_of_ge h (P.cross ((P.member_tag hx').symm.trans h₁)
    ((P.member_tag hy').symm.trans h₂) hn hx' hy')

theorem atom_here {x : α} (h : x ∈ P.layout.region z) : P.atom x ∈ P.layout.atoms z := by
  obtain ⟨i,hi,hx⟩ := (Slab.mem_cover_iff _ _ _).mp h
  exact (P.mem_atom.mp hx).symm ▸ hi

theorem closed_of_cut (h : Cut P.layout.A (P.layout.atoms z) S T) : P.Closed z S := by
  intro x hx y hy hd
  have hx' : x ∈ P.members (P.atom x) := P.mem_atom.mpr rfl
  have hy' : y ∈ P.members (P.atom x) := P.mem_atom.mpr (P.component hx hy hd).symm
  rcases h.atoms _ (P.atom_here hx) with hs | ht
  · exact iff_of_true (hs hx') (hs hy')
  · exact iff_of_false (fun h' => disjoint_left.mp h.disjoint h' (ht hx'))
      (fun h' => disjoint_left.mp h.disjoint h' (ht hy'))

theorem homogeneous (hc : P.Closed z S) {i : P.Index} (hi : i ∈ P.layout.atoms z)
    {x : α} (hx : x ∈ P.members i) (hs : x ∈ S) : P.members i ⊆ S := by
  by_contra hn
  have hn' : P.members i ∩ S ≠ P.members i := fun hh => hn (inter_eq_left.mp hh)
  obtain ⟨e,he,hcross⟩ := (P.atomTree i).spans _ inter_subset_left
    ⟨x,mem_inter.mpr ⟨hx,hs⟩⟩ hn'
  obtain ⟨ha,hb,hd⟩ := (P.atomTree i).edges e he
  have hh := hc e.1 (atom_subset_cover _ hi ha) e.2 (atom_subset_cover _ hi hb) hd
  rcases hcross with h | h
  · exact (mem_sdiff.mp h.2).2 (mem_inter.mpr ⟨hb,hh.mp (mem_inter.mp h.1).2⟩)
  · exact (mem_sdiff.mp h.2).2 (mem_inter.mpr ⟨ha,hh.mpr (mem_inter.mp h.1).2⟩)

theorem cut_of_closed (hwhole : S ∪ T = P.layout.region z) (hd : Disjoint S T)
    (hc : P.Closed z S) : Cut P.layout.A (P.layout.atoms z) S T := by
  refine ⟨hwhole,hd,fun i hi => ?_⟩
  by_cases hh : ∃ x ∈ P.members i, x ∈ S
  · obtain ⟨x,hx,hs⟩ := hh
    exact Or.inl (P.homogeneous hc hi hx hs)
  · right
    intro x hx
    have hv : x ∈ P.layout.region z := atom_subset_cover _ hi hx
    rw [← hwhole,mem_union] at hv
    exact hv.resolve_left (fun hs => hh ⟨_,hx,hs⟩)

end Current.Active

namespace Host.Epoch.Projection
variable {L : Type*} [Fintype L] {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m} (J : Projection W g)

theorem rep_image {S : Finset (Fin g.size)} {i : Fin g.size} :
    g.rep i ∈ S.image g.rep ↔ i ∈ S := by simp [g.rep_injective.eq_iff]

theorem closed_iff (z : W.current.Survivor) (S : Finset (Fin g.size)) :
    J.old.Closed (back W z) (S.image g.rep) ↔ J.active.Closed z S := by
  constructor
  · intro h i hi j hj hd
    have hh := h (g.rep i) ((J.region z) ▸ mem_image_of_mem _ hi)
      (g.rep j) ((J.region z) ▸ mem_image_of_mem _ hj) hd
    simpa only [rep_image] using hh
  · intro h i hi j hj hd
    rw [← J.region] at hi hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    rw [rep_image,rep_image]
    exact h u hu v hv hd

theorem cut_to_birth {z : W.current.Survivor} {S T : Finset (Fin g.size)}
    (h : Cut J.active.layout.A (J.active.layout.atoms z) S T) :
    Cut J.old.layout.A (J.old.layout.atoms (back W z)) (S.image g.rep) (T.image g.rep) := by
  refine J.old.cut_of_closed ?_ ?_ ((J.closed_iff z S).mpr (J.active.closed_of_cut h))
  · rw [← image_union,h.whole]
    exact J.region z
  · refine disjoint_left.mpr ?_
    intro x ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact disjoint_left.mp h.disjoint hi (rep_image.mp hb)

theorem subset_image {z : W.current.Survivor} {S : Finset (Fin m)}
    (h : S ⊆ J.old.layout.region (back W z)) :
    ∃ U ⊆ J.active.layout.region z, U.image g.rep = S := by
  rw [← J.region] at h
  exact subset_image_iff.mp h

theorem cut_to_live {z : W.current.Survivor} {S₀ T₀ : Finset (Fin m)}
    (h : Cut J.old.layout.A (J.old.layout.atoms (back W z)) S₀ T₀) :
    ∃ S T, Cut J.active.layout.A (J.active.layout.atoms z) S T ∧
      S.image g.rep = S₀ ∧ T.image g.rep = T₀ := by
  have hw : S₀ ∪ T₀ = J.old.layout.region (back W z) := h.whole
  obtain ⟨S,hs,rfl⟩ := J.subset_image (subset_union_left.trans hw.le)
  obtain ⟨T,ht,rfl⟩ := J.subset_image (subset_union_right.trans hw.le)
  refine ⟨S,T,J.active.cut_of_closed ?_ ?_ ((J.closed_iff z S).mp
    (J.old.closed_of_cut h)),rfl,rfl⟩
  · apply (image_injective g.rep_injective)
    rw [image_union,hw,J.region]
  · exact disjoint_left.mpr (fun _ hi hj =>
      disjoint_left.mp h.disjoint (mem_image_of_mem _ hi) (mem_image_of_mem _ hj))

end Host.Epoch.Projection
end
end SFM.CenterUpdate
