module

public import SFM.LiveProgressPersistence
public import SFM.LiveProgressSaved

/-!
# Sparse fields with a common birth record

The clipped coordinates of a low support depend at birth only on the
support itself, its radius, the birth distances and the common mesh.
Holding these fixed gives equality of every offset at an unchanged
vertex. On the high supports the value is zero there regardless of
the current support.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Finset CenterUpdate RestrictionAudit Sparse
open scoped Classical
noncomputable section

variable {n d : ℕ} {s : Budget.Scale}

open CenterUpdate.Host.Epoch
section
variable {L V Ω : Type} [Fintype L] [Fintype Ω] [Fintype V] [DecidableEq V]
  {A : Host.Epoch s n V L Ω} {R T R' T' : A.Row} {Z Z' : Finset V}
  (W : A.Watch R T Z) (Y : A.Watch R' T' Z') (f : A.SlotIndex)

omit [DecidableEq V] in
theorem at_birth : W.current.birth = A.first := rfl

omit [DecidableEq V] in
theorem reference_eq : original W.current = A.line.intervals.angle ∅
    (s.p (-31360000)) A.first.p (round s).toReal := rfl

omit [DecidableEq V] in
theorem initial_metric (hf : W.current.G.factor f = Y.current.G.factor f) :
    edge (old_distance W.current (W.current.G.factor f)) (original W.current) =
    edge (old_distance Y.current (Y.current.G.factor f)) (original Y.current) := by
  rw [reference_eq,reference_eq,hf]
  have h : old_distance W.current (Y.current.G.factor f) =
      old_distance Y.current (Y.current.G.factor f) := by
    funext i j
    rw [old_distance,old_distance,at_birth,at_birth]
  rw [h]

end

namespace Projection
open CenterUpdate.Host.Epoch
variable {L Ω : Type} [Fintype L] [Fintype Ω] {m : ℕ}
  {A : Host.Epoch s n (Index m) L Ω} {R T R' T' : A.Row} {Z Z' : Finset (Index m)}
  {W : A.Watch R T Z} {Y : A.Watch R' T' Z'} {g g' : Ground m}
  (J : Projection W g) (J' : Projection Y g')
  {k k' : A.SlotIndex} (D : Design W.current k n d) (D' : Design Y.current k' n d)
  (f : A.SlotIndex)

theorem saved_eq (he : W.current.G.factor f ≤ s.p (-960000) →
      W.current.G.outside f = Y.current.G.outside f)
    (hd : D.sheets.depth f = D'.sheets.depth f) :
    saved W.current f (D.sheets.grid f) = saved Y.current f (D'.sheets.grid f) :=
  saved_congr W.current Y.current f (D.sheets.grid f) (D'.sheets.grid f) rfl he hd (initial_metric W Y f rfl)

theorem same_field (he : W.current.G.factor f ≤ s.p (-960000) →
      W.current.G.outside f = Y.current.G.outside f)
    (hd : D.sheets.depth f = D'.sheets.depth f)
    (t : FieldIndex n (Fintype.card (Index m)))
    (hZ : Z ⊆ Z') {a : Fin m} (ha : a ∉ Y.moved)
    {i : Fin g.size} {i' : Fin g'.size} (hi : g.labels a = .inr i)
    (hi' : g'.labels a = .inr i') :
    D.extra J.active (f,t) (J.active.atom i) =
      D'.extra J'.active (f,t) (J'.active.atom i') := by
  refine (D.sheets.unchanged f t _ (old_mark J (earlier hZ ha) hi).2).trans ?_
  rw [saved_eq D D' f he hd,stable_mark J J' hZ ha hi hi']
  exact (D'.sheets.unchanged f t _ (old_mark J' ha hi').2).symm

theorem same_phase (he : W.current.G.factor f ≤ s.p (-960000) →
      W.current.G.outside f = Y.current.G.outside f)
    (hd : D.sheets.depth f = D'.sheets.depth f)
    (t : FieldIndex n (Fintype.card (Index m)))
    (hZ : Z ⊆ Z') {a : Fin m} (ha : a ∉ Y.moved)
    {i : Fin g.size} {i' : Fin g'.size} (hi : g.labels a = .inr i)
    (hi' : g'.labels a = .inr i') (u : ℕ)
    (hu : u < count (slope (Index m) d)
      (BaseField.span (Repair.Dyadic.unit d) (D.sheets.depth f)) (W.current.G.factor f) t.1) :
    angles (slope (Index m) d) (fraction (Index m) n) (Repair.Dyadic.unit d)
      (D.sheets.depth f) (D.sheets.data f) t (lift J.active) u (J.active.atom i) =
    angles (slope (Index m) d) (fraction (Index m) n) (Repair.Dyadic.unit d)
      (D'.sheets.depth f) (D'.sheets.data f) t (lift J'.active) u (J'.active.atom i') :=
  same_angle _ _ (D.sheets.valid f) (D'.sheets.valid f) t
    (i := J.active.mark (J.active.atom i)) (j := J'.active.mark (J'.active.atom i'))
    rfl hd (same_field J J' D D' f he hd t hZ ha hi hi') u hu

end Projection
end
end SFM.LiveProgress.Reset
