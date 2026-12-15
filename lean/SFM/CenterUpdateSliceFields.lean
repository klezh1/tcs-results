module

public import SFM.CenterUpdateSliceValue

/-!
# Snapshot comparison fields on a shared local band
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

structure Fixed : Prop where
  bank : ∀ i : Segment J a b, ∀ j z, (D.bank j).raw z (J.active.mark i) =
    (D'.bank j).raw z (J'.active.mark (C.localEquiv i))
  aux : ∀ i : Segment J a b, ∀ u, D.aux u (J.active.mark i) =
    D'.aux u (J'.active.mark (C.localEquiv i))

theorem fixed_quiet (hbank : ∀ j z i, (D.bank j).raw z i = (D'.bank j).raw z i)
    (haux : D.aux = D'.aux) : C.Fixed D D' where
  bank i j z := by rw [C.mark_eq,hbank]
  aux i u := by rw [C.mark_eq,haux]

theorem fixed_reset (hZ : Z ⊆ Z') (hm : ∀ i : Segment J a b, J.delegate i ∉ Y.moved)
    {v : Reference m d} (h : Uses D v) (h' : Uses D' v)
    (hk : s.p (-960000) < W.current.G.factor k)
    (hk' : s.p (-960000) < Y.current.G.factor k') : C.Fixed D D' := by
  have ho (i : Segment J a b) : J.active.mark i ∉ Z' :=
    (W.unexposed Y hZ (hm i)).2.2.2
  constructor
  · intro i j z
    rw [← C.mark_eq,h _ _ _ (fun hi => ho i (hZ hi)),h' _ _ _ (ho i)]
  · intro i u
    rw [← C.mark_eq]
    have hx : J.active.mark i ∈ W.current.G.outside k := by
      by_contra hx
      exact ho i (hZ (W.current.high k hk _ hx))
    have hy : J.active.mark i ∈ Y.current.G.outside k' := by
      by_contra hy
      exact ho i (Y.current.high k' hk' _ hy)
    exact (D.net.vanishes u _ hx).trans (D'.net.vanishes u _ hy).symm

theorem pull_eq (h : C.Fixed D D') (i : Segment J a b)
    (dir : Windows.Direction (Fintype.card (Index m)) d) :
    Windows.pull D.bank (plateau d) (lift J.active) dir i =
    Windows.pull D'.bank (plateau d) (lift J'.active) dir (C.localEquiv i) := by
  simp only [Windows.pull,angle,Function.comp_apply]
  have he : ∀ j z, (D.bank j).raw z (lift J.active i) =
    (D'.bank j).raw z (lift J'.active (C.localEquiv i)) := h.bank i
  rw [he]

theorem signed_eq (h : C.Fixed D D') (i : Segment J a b)
    (u : Core (Index m) d ⊕ Sparse.Slot (Fintype.card (Index m))) :
    D.both J.active u i = D'.both J'.active u (C.localEquiv i) := by
  rcases u with (_ | ⟨j,z⟩) | u
  · exact congrArg (· / 16) (C.q_eq i)
  · exact congrArg (roundRamp (plateau d) (Repair.Dyadic.unit d) j.val) (h.bank i j z)
  · exact h.aux i u

end Clean
end
end SFM.LiveProgress.Reset.Projection
