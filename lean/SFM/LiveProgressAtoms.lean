module

public import SFM.LiveProgressDesign
public import SFM.SparseRecorded

/-!
# Physical pressure inputs from a retained center

The same retained law determines the atom disagreement metric and
the measured probe. The chart uses the drift bound between reset and
launch. Connectivity, edge control and the high-support exposure
guard use the original slab partition.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Finset CenterUpdate
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ]
  {s : Budget.Scale} {H : Current s V Ω σ κ}
  [Fintype α] [DecidableEq α] (P : H.Active α)

theorem connected (i : P.Index) :
    Sparse.Connected (P.members i) P.distance (s.p (-31680000)) := by
  intro U hu hn he
  obtain ⟨e,he,hp⟩ := (P.atomTree i).spans U hu hn he
  have hd := ((P.atomTree i).edges e he).2.2
  rcases hp with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨_,a,_,b,hd⟩
  · exact ⟨_,a,_,b,(P.pseudo.symm _ _).le.trans hd⟩

variable [Fintype σ] [LinearOrder β] {r : α ↪ β}
  {t : Slab.Scale P.Index} {A : Frame P.layout r t Ω} (R : P.OnRows A)

theorem exposed_gap {i j : P.Index} (hi : P.mark i ∈ H.marks)
    (hj : P.leader j ∈ P.layout.treated) :
    20 * s.p (-31360000) ≤ |H.birth.p (P.mark i) - H.birth.p (P.mark j)| := by
  have he : H.tag (P.mark j) ≠ none := (P.treated _).mp hj
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp he
  obtain ⟨⟨hl,hu⟩,hs⟩ := H.tag_eq.mp hz
  rcases hs (P.mark i) hi with hx | hx
  · linarith only [hx, hl,neg_le_abs (H.birth.p (P.mark i) - H.birth.p (P.mark j))]
  · linarith only [hx, hu,le_abs_self (H.birth.p (P.mark i) - H.birth.p (P.mark j))]

include R

theorem distance (x y : α) : A.distance x y = H.now.raw (P.vertex x) (P.vertex y) :=
  R.distance x y

theorem chart (k : κ) :
    Sparse.Chart (lift P) P.angular (Sparse.pull H.G (lift P))
      (fun i j => A.distance (P.leader i) (P.leader j))
      (edge (H.G.scaled k) H.q) (H.G.factor k) 2 := by
  have ht := H.reset.stored_range H.now (H.base_mass.trans (reject_small s))
    (H.mass.trans (reject_small s)) (b_small s) H.stored
  refine ⟨edge_pseudo (H.G.scaled_pseudo k) H.q, fun _ _ => rfl, ?_, ?_⟩
  · intro i j
    rw [distance P R]
    change H.reset.raw (P.mark i) (P.mark j) ≤ 2 * H.now.raw (P.mark i) (P.mark j)
    linarith only [(ht (P.mark i) (P.mark j)).1]
  · intro i j
    rw [distance P R]
    exact (ht (P.mark i) (P.mark j)).2

theorem atoms (k : κ) :
    Sparse.Atoms s P.layout P.distance A.distance (H.birth.p ∘ lift P) (lift P)
      (H.G.outside k) (H.G.factor k) := by
  refine ⟨fun i _ => connected P i, fun i _ => P.member_count i, ?_, ?_, ?_⟩
  · intro i hi x hx y hy _
    have ht : H.treated (P.mark i) := (P.treated _).mp hi
    have h₁ := H.tag_free (fun h => ht ((P.member_tag hx).symm.trans h))
    have h₂ := H.tag_free (fun h => ht ((P.member_tag hy).symm.trans h))
    rw [distance P R]
    exact H.birth.treated_edge H.now H.marks H.fresh (xi_small s)
      (H.mass.trans (reject_small s)) (b_small s) H.off h₁ h₂ le_rfl
  · intro hk i hi j hj
    exact exposed_gap P (H.high k hk _ hi) hj
  · intro i j
    rw [distance P R]
    change 9 * |H.birth.p (P.mark i) - H.birth.p (P.mark j)| ≤
      10 * (H.now.raw (P.mark i) (P.mark j) + s.p (-31360000))
    have hu := H.birth.p_gap (P.mark i) (P.mark j)
    have hv := H.birth.fresh_range H.now H.fresh (xi_small s) (P.mark i) (P.mark j)
    have hw := H.now.d_close H.mass (P.mark i) (P.mark j)
    linarith only [hu, hv.1, (abs_sub_le_iff.mp hw).1]

end
end SFM.LiveProgress.Reset
