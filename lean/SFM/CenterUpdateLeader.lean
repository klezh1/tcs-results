module

public import SFM.CenterUpdateCorners

/-!
# Preservation of atom representatives

Short edges on surviving slabs agree exactly at birth and in the live
quotient. The priority of an active vertex is its original, fixed
priority, so the representative selected from each component also
agrees. This transfers low-slab bit equalities along with the addresses.
-/

@[expose] public section
namespace SFM.CenterUpdate
open Finset Budget Interleave Slab RestrictionAudit
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type*} [Fintype V] [Fintype Ω] [Fintype κ] {s : Budget.Scale}
    {H : Current s V Ω σ κ} [Fintype α] [DecidableEq α]

namespace Current.Active
variable (P : H.Active α)

theorem atom_closed (z : H.Survivor) (i : P.Index) : P.Closed z (P.members i) := by
  intro x hx y hy hd
  rw [P.mem_atom,P.mem_atom,P.component hx hy hd]

theorem leader_min {i : P.Index} {x : α} (h : x ∈ P.members i) :
    H.priority (P.vertex (P.leader i)) ≤ H.priority (P.vertex x) :=
  (exists_min_image (P.members i) (fun y => H.priority (P.vertex y)) (P.has i)).choose_spec.2 x h

end Current.Active

namespace Host.Epoch.Projection
variable {L : Type*} [Fintype L] {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m} (J : Projection W g)
    {z : W.current.Survivor} {x : Fin g.size}

theorem image_part (hx : x ∈ J.active.layout.region z) :
    (J.active.members (J.active.atom x)).image g.rep =
      J.old.members (J.old.atom (g.rep x)) := by
  have hx' : g.rep x ∈ J.old.layout.region (back W z) :=
    (J.region z) ▸ mem_image_of_mem _ hx
  have h₁ := J.active.atom_here hx
  have h₂ := J.old.atom_here hx'
  have ha : x ∈ J.active.members (J.active.atom x) := J.active.mem_atom.mpr rfl
  have hb : g.rep x ∈ J.old.members (J.old.atom (g.rep x)) := J.old.mem_atom.mpr rfl
  apply Subset.antisymm
  · have hsub : J.old.members (J.old.atom (g.rep x)) ⊆ J.old.layout.region (back W z) :=
      atom_subset_cover _ h₂
    obtain ⟨U,_,hu⟩ := J.subset_image hsub
    have hc := J.old.atom_closed (back W z) (J.old.atom (g.rep x))
    rw [← hu] at hc hb ⊢
    exact image_mono g.rep (J.active.homogeneous ((J.closed_iff z U).mp hc) h₁ ha
      (rep_image.mp hb))
  · exact J.old.homogeneous ((J.closed_iff z _).mpr (J.active.atom_closed z _))
      h₂ hb (mem_image_of_mem _ ha)

include J in
theorem order_injective {i j : Fin m} (h : E.order (.inr i) = E.order (.inr j)) : i = j := by
  simp only [order,priority,J.naming.low,J.naming.high,reduceCtorEq,or_self,ite_false,
    Nat.add_right_cancel_iff] at h
  exact Sum.inr.inj ((Fintype.equivFin (Index m)).injective (Fin.ext h))

theorem rep_eq (hx : x ∈ J.active.layout.region z) :
    g.rep (J.active.layout.rep x) = J.old.layout.rep (g.rep x) := by
  have ha := J.image_part hx
  have hu := mem_image_of_mem g.rep (J.active.inside (J.active.atom x))
  rw [ha] at hu
  have hv := J.old.inside (J.old.atom (g.rep x))
  rw [← ha] at hv
  obtain ⟨y,hy,he⟩ := mem_image.mp hv
  apply J.order_injective
  apply le_antisymm
  · change E.order (.inr (g.rep (J.active.leader _))) ≤
      E.order (.inr (J.old.leader (J.old.atom (g.rep x))))
    rw [← he]
    exact J.active.leader_min hy
  · exact J.old.leader_min hu

end Host.Epoch.Projection
end
end SFM.CenterUpdate
