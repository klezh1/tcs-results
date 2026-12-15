module

public import SFM.LiveProgressAngles
public import SFM.CenterUpdateMotion
public import SFM.CenterUpdateLeader

/-!
# Unmoved birth representatives

An unmoved original coordinate either remains a singleton or belongs
to the same surviving slab with the same representative. In both cases
the representative itself lies outside the exposed set.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Finset CenterUpdate RestrictionAudit
open scoped Classical
noncomputable section

variable {Ω V σ κ α : Type} [Fintype Ω] [Fintype V] [Fintype κ]
  [Fintype α] [DecidableEq α] [Fintype σ] {s : Budget.Scale}
  {H : Current s V Ω σ κ}

theorem not_exposed {i : V} (h : H.treated i) : i ∉ exposed H := by
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨hi,hs⟩ := H.tag_eq.mp hz
  intro he
  rcases H.intervals.exposed_iff.mp he with hm | ⟨u,hu,hb⟩
  · exact H.tag_free h hm
  · obtain rfl := H.intervals.unique hi hu
    exact hb hs

omit [Fintype σ] in
theorem singleton (P : H.Active α) (x : α) (hx : H.tag (P.vertex x) = none) :
    P.mark (P.atom x) = P.vertex x := by
  have hh : P.leader (P.atom x) ∈ P.part x := P.inside (P.atom x)
  rw [P.part_none hx,mem_singleton] at hh
  exact congrArg P.vertex hh

namespace Projection
open CenterUpdate.Host.Epoch

variable {L : Type} [Fintype L] {n m : ℕ}
  {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
  {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
  (J : Projection W g) (J' : Projection Y g')

theorem unmoved {a : Fin m} (ha : a ∉ W.moved) :
    (.inr a : Index m) ∉ exposed W.current :=
  fun h => ha (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem earlier (hZ : Z ⊆ Z') {a : Fin m} (ha : a ∉ Y.moved) :
    a ∉ W.moved := by
  intro h
  rcases E.line.intervals.exposed_iff.mp (mem_filter.mp h).2 with hz | ⟨z,hz,hb⟩
  · exact (W.unexposed Y hZ ha).2.2.2 (hZ hz)
  · apply unmoved ha
    exact E.line.intervals.exposed_iff.mpr (.inr
      ⟨z,hz,fun hs => hb (fun j hj => hs j (hZ hj))⟩)

theorem old_mark {a : Fin m} {i : Fin g.size} (ha : a ∉ W.moved)
    (hi : g.labels a = .inr i) :
    J.active.mark (J.active.atom i) = J.old.mark (J.old.atom a) ∧
      J.active.mark (J.active.atom i) ∉ exposed W.current := by
  have hf : (.inr a : Index m) ∉ Z := (W.unexposed W (Subset.refl _) ha).2.2.2
  have he : g.rep i = a :=
    (Projection.rekey_eq (Projection.label_iff.mpr hi)).symm.trans (J.off hf)
  have hv : J.active.vertex i = .inr a := congrArg Sum.inr he
  have hh : E.initial.tag (J.old.vertex a) = W.current.tag (J.active.vertex i) := by
    rw [hv]
    exact E.line.intervals.outside_tag (empty_subset _) (unmoved ha)
  cases ht : W.current.tag (J.active.vertex i) with
  | none =>
    rw [singleton J.active _ ht, singleton J.old _ (hh.trans ht),hv]
    exact ⟨rfl,unmoved ha⟩
  | some z =>
    have hc : i ∈ J.active.layout.region (⟨z,(W.current.tag_eq.mp ht).2⟩) := by
      rw [J.active.layout_region]
      exact J.active.mem_region.mpr ht
    have hp := J.rep_eq hc
    rw [he] at hp
    have hz := J.active.member_tag (J.active.mem_atom.mpr (rfl : J.active.atom i = _))
    exact ⟨congrArg Sum.inr hp,not_exposed (by
      change W.current.tag _ ≠ none
      rw [← hz,ht]
      simp)⟩

theorem stable_mark (hZ : Z ⊆ Z') {a : Fin m} (ha : a ∉ Y.moved)
    {i : Fin g.size} {i' : Fin g'.size} (hi : g.labels a = .inr i)
    (hi' : g'.labels a = .inr i') :
    J.active.mark (J.active.atom i) = J'.active.mark (J'.active.atom i') :=
  (old_mark J (earlier hZ ha) hi).1.trans (old_mark J' ha hi').1.symm

end Projection
end
end SFM.LiveProgress.Reset
