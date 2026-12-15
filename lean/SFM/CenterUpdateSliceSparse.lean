module

public import SFM.CenterUpdateSliceFields
public import SFM.LiveProgressPhase
public import SFM.LiveProgressRecorded

/-!
# Every sparse measurement coordinate on the shared band
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g') {a b : ℝ}

open BaseField
namespace Clean
variable {J J'} (C : Clean J J' a b)
    {d : ℕ} {k k' : E.SlotIndex}
    (D : Design W.current k n d) (D' : Design Y.current k' n d)

open Sparse Repair.Dyadic
variable (f : E.SlotIndex)

structure Sheet : Prop where
  depth : D.sheets.depth f = D'.sheets.depth f
  coordinate : ∀ i : Segment J a b, ∀ t : FieldIndex n (Fintype.card (Index m)),
    D.extra J.active (f,t) i = D'.extra J'.active (f,t) (C.localEquiv i)

theorem sheet_quiet (hd : D.sheets.depth f = D'.sheets.depth f)
    (hv : D.sheets.data f = D'.sheets.data f) : C.Sheet D D' f := by
  refine ⟨hd,?_⟩
  intro i t
  change entry (E.D.radius f.1) (slope (Index m) d) (fraction (Index m) n) (unit d)
      (D.sheets.depth f) (D.sheets.data f) t (J.active.mark i) =
    entry (E.D.radius f.1) (slope (Index m) d) (fraction (Index m) n) (unit d)
      (D'.sheets.depth f) (D'.sheets.data f) t (J'.active.mark (C.localEquiv i))
  rw [C.mark_eq,hv,hd]

theorem sheet_reset (hd : D.sheets.depth f = D'.sheets.depth f)
    (he : W.current.G.factor f ≤ s.p (-960000) →
      W.current.G.outside f = Y.current.G.outside f)
    (hZ : Z ⊆ Z') (hm : ∀ i : Segment J a b, J.delegate i ∉ Y.moved) : C.Sheet D D' f := by
  refine ⟨hd,?_⟩
  intro i t
  have hi : g.labels (J.delegate i) = .inr (J.active.leader i) :=
    Projection.label_iff.mp (Projection.selected g _)
  have hj : g'.labels (J.delegate i) = .inr (J'.active.leader (C.localEquiv i)) := by
    rw [C.delegate_eq i]
    exact Projection.label_iff.mp (Projection.selected g' _)
  have ht := same_field J J' D D' f he hd t hZ (hm i) hi hj
  rw [J.active.mem_atom.mp (J.active.inside i),
    J'.active.mem_atom.mp (J'.active.inside (C.localEquiv i))] at ht
  exact ht

theorem fresh_eq (h : C.Sheet D D' f) (i : Segment J a b)
    (j : FieldIndex n (Fintype.card (Index m)))
    (u : Option (FieldIndex n (Fintype.card (Index m)))) :
    D.fresh J.active (f,j) u i = D'.fresh J'.active (f,j) u (C.localEquiv i) := by
  cases u with
  | none => rfl
  | some t => exact h.coordinate i t

theorem angles_eq (h : C.Sheet D D' f) (i : Segment J a b)
    (t : FieldIndex n (Fintype.card (Index m))) (u : ℕ)
    (hu : u < count (slope (Index m) d)
      (BaseField.span (unit d) (D.sheets.depth f)) (W.current.G.factor f) t.1) :
    angles (slope (Index m) d) (fraction (Index m) n) (unit d)
      (D.sheets.depth f) (D.sheets.data f) t (lift J.active) u i =
    angles (slope (Index m) d) (fraction (Index m) n) (unit d)
      (D'.sheets.depth f) (D'.sheets.data f) t (lift J'.active) u (C.localEquiv i) :=
  same_angle _ _ (D.sheets.valid f) (D'.sheets.valid f) t
    (i := J.active.mark i) (j := J'.active.mark (C.localEquiv i)) rfl h.depth
    (h.coordinate i t) u hu

end Clean
end
end SFM.LiveProgress.Reset.Projection
