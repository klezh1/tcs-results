module

public import SFM.CenterUpdateLattice
public import SFM.RepairCuts
public import SFM.RepairPrepend

/-!
# The repaired physical cuts cover all retained thresholds

Maintain the integer cuts on birth labels, with the permanently
pinned labels in their common prefix. Every live angular threshold,
including the top endpoint, expands to one of these addresses.
-/

@[expose] public section
namespace SFM.CenterUpdate
open Finset Budget RestrictionAudit Repair.Dyadic
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Scale}
    {H : Current s V Ω σ κ} [Fintype α] [DecidableEq α]

theorem Current.Active.mem_cut (P : H.Active α) (t : ℝ) (x : α) :
    x ∈ P.layout.cut t ↔ t ≤ H.q (P.vertex x) := by
  rw [Slab.Layout.cut,Slab.mem_cover_iff]
  constructor
  · rintro ⟨i,hi,hx⟩
    rw [P.member_angle hx]
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  · intro h
    have hx : x ∈ P.members (P.atom x) := P.mem_atom.mpr rfl
    refine ⟨P.atom x,List.mem_filter.mpr ⟨P.all _,decide_eq_true ?_⟩,hx⟩
    rw [P.member_angle hx] at h
    exact h

namespace Host.Epoch.Projection
variable {L γ K : Type} [Fintype L] [Fintype γ] [DecidableEq γ] {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m} (J : Projection W g)
    (ρ : Labels γ (Fin m)) (x : Repair.Layout (Fin m) K)

def blocks (i : Fin m) := univ.filter fun a => ρ a = .inr i

theorem apart : Repair.Apart (expand ρ ∅) (blocks ρ) := by
  intro i j h
  refine disjoint_left.mpr ?_
  intro a ha hb
  exact h (Sum.inr.inj (((mem_filter.mp (mem_sdiff.mp ha).1).2).symm.trans
    (mem_filter.mp (mem_sdiff.mp hb).1).2))

theorem physical_expansion :
    Repair.expand (expand ρ ∅) (blocks ρ) = expand ρ := by
  funext S
  ext i
  rw [Repair.expand,mem_union,mem_expand,mem_expand,mem_biUnion]
  cases h : ρ i <;> simp [blocks,h,RestrictionAudit.selected]

theorem level_index {t : ℝ} (ht : t ∈ levels J.active.layout) :
    ∃ j ∈ Icc 1 (size (mesh s)), t = Folds.tick 0 (unit (mesh s)) j := by
  rcases mem_insert.mp ht with h | h
  · exact ⟨_,mem_Icc.mpr ⟨size_pos _,le_rfl⟩,by simp [h,Folds.tick,size_unit]⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  let a := J.active.leader i
  exact ⟨W.position (g.rep a),mem_Icc.mpr ⟨(J.interior a).1,(J.interior a).2.le⟩,rfl⟩

theorem birth_cut (hx : x.pos = W.position) {j : ℕ} (hj : j ∈ Icc 1 (size (mesh s))) :
    expand g.labels (J.active.layout.cut (Folds.tick 0 (unit (mesh s)) j)) =
      Repair.above x j := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  ext i
  rw [mem_expand,Repair.mem_above,hx]
  cases h : g.labels i with
  | inl b =>
    rw [J.pin_pos h]
    cases b <;> simp [RestrictionAudit.selected,hu,show ¬j ≤ 0 by omega]
  | inr k =>
    rw [J.pos_eq (label_iff.mpr h)]
    change k ∈ J.active.layout.cut _ ↔ _
    rw [J.active.mem_cut]
    exact (Folds.tick_increasing 0 (unit_pos (mesh s))).le_iff_le

theorem threshold (hx : x.pos = W.position) {t : ℝ} (ht : t ∈ levels J.active.layout) :
    expand (compose ρ g.labels) (J.active.layout.cut t) ∈
      Repair.cuts (expand ρ ∅) (blocks ρ) (size (mesh s)) x := by
  obtain ⟨j,hj,rfl⟩ := J.level_index ht
  exact mem_image.mpr ⟨j,hj,by rw [Repair.cut,physical_expansion,expand_compose,J.birth_cut x hx hj]⟩

end Host.Epoch.Projection
end
end SFM.CenterUpdate
