module

public import SFM.LiveProgressMoving
public import SFM.BaseFieldPullback

/-!
# Primary fields on the unchanged birth labels

A reset may use a different bank on the affected vertices. Agreement
of the raw ramps on unmarked vertices gives equality of each individual
angular mask at every unchanged birth label. For the auxiliary fields
the common value there is zero.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch BaseField
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {n m d : ℕ} {s : Budget.Scale}
  {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
  {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
  (J : Projection W g) (J' : Projection Y g')
  {k k' : E.SlotIndex} (D : Design W.current k n d) (D' : Design Y.current k' n d)

abbrev Reference (m d : ℕ) :=
  Fin (d+1) → RampSlot (Fintype.card (Index m)) → Index m → ℝ

def Uses (v : Reference m d) : Prop :=
  ∀ j z i, i ∉ Z → (D.bank j).raw z i = v j z i

theorem unchanged (hZ : Z ⊆ Z') {a : Fin m} (ha : a ∉ Y.moved)
    {i : Fin g.size} {i' : Fin g'.size} (hi : g.labels a = .inr i)
    (hi' : g'.labels a = .inr i') {v : Reference m d} (h : Uses D v) (h' : Uses D' v)
    (j : Fin (d+1)) (z : RampSlot (Fintype.card (Index m))) :
    (D.bank j).raw z (lift J.active (J.active.atom i)) =
      (D'.bank j).raw z (lift J'.active (J'.active.atom i')) := by
  have hx : J'.active.mark (J'.active.atom i') ∉ Z' :=
    fun hs => (old_mark J' ha hi').2 (marked Y.current hs)
  change (D.bank j).raw z (J.active.mark _) = (D'.bank j).raw z (J'.active.mark _)
  rw [stable_mark J J' hZ ha hi hi',h _ _ _ (fun hz => hx (hZ hz)),h' _ _ _ hx]

theorem pull (hZ : Z ⊆ Z') {a : Fin m} (ha : a ∉ Y.moved)
    {i : Fin g.size} {i' : Fin g'.size} (hi : g.labels a = .inr i)
    (hi' : g'.labels a = .inr i') {v : Reference m d} (h : Uses D v) (h' : Uses D' v)
    (dir : Windows.Direction (Fintype.card (Index m)) d) :
    Windows.pull D.bank (plateau d) (lift J.active) dir (J.active.atom i) =
      Windows.pull D'.bank (plateau d) (lift J'.active) dir (J'.active.atom i') := by
  simp only [Windows.pull,angle,Function.comp_apply]
  rw [unchanged J J' D D' hZ ha hi hi' h h']

theorem position (hZ : Z ⊆ Z') {a : Fin m} (ha : a ∉ Y.moved)
    {i : Fin g.size} {i' : Fin g'.size} (hi : g.labels a = .inr i)
    (hi' : g'.labels a = .inr i') :
    J.active.layout.q (J.active.atom i) = J'.active.layout.q (J'.active.atom i') := by
  have hh : W.current.q (.inr a) = Y.current.q (.inr a) := by
    rw [← W.physical,← Y.physical,(W.unexposed Y hZ ha).1]
  have hx := J.same_angle a
  have hy := J'.same_angle a
  rw [hi] at hx
  rw [hi'] at hy
  exact (J.active.member_angle (J.active.mem_atom.mpr rfl)).symm.trans
    (hx.symm.trans (hh.trans (hy.trans (J'.active.member_angle (J'.active.mem_atom.mpr rfl)))))

theorem auxiliary (hk : s.p (-960000) < W.current.G.factor k)
    {a : Fin m} (ha : a ∉ W.moved) {i : Fin g.size} (hi : g.labels a = .inr i)
    (u : Sparse.Slot (Fintype.card (Index m))) :
    D.aux u (lift J.active (J.active.atom i)) = 0 := by
  apply D.net.vanishes
  by_contra ho
  exact (old_mark J ha hi).2 (marked W.current (W.current.high k hk _ ho))

theorem signed (hZ : Z ⊆ Z') {a : Fin m} (ha : a ∉ Y.moved)
    {i : Fin g.size} {i' : Fin g'.size} (hi : g.labels a = .inr i)
    (hi' : g'.labels a = .inr i') {v : Reference m d} (h : Uses D v) (h' : Uses D' v)
    (hk : s.p (-960000) < W.current.G.factor k)
    (hk' : s.p (-960000) < Y.current.G.factor k')
    (u : Core (Index m) d ⊕ Sparse.Slot (Fintype.card (Index m))) :
    D.both J.active u (J.active.atom i) = D'.both J'.active u (J'.active.atom i') := by
  rcases u with (_ | ⟨j,z⟩) | u
  · exact congrArg (· / 16) (position J J' hZ ha hi hi')
  · exact congrArg (roundRamp (plateau d) (Repair.Dyadic.unit d) j.val)
      (unchanged J J' D D' hZ ha hi hi' h h' j z)
  · exact (auxiliary J D hk (earlier hZ ha) hi u).trans (auxiliary J' D' hk' ha hi' u).symm

end
end SFM.LiveProgress.Reset.Projection
