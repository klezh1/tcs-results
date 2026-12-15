module

public import SFM.LiveProgressStationary

/-!
# Sparse members of a quiet exposed class

The chosen representative of a zero-distance class may change.
Each sparse coordinate is already constant before quantization on
such a class. This also compares its published phases.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset Sparse CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch Repair.Dyadic
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T T' : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R T' Z} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')
    (A : E.Palette) (hz : (Z.card : ℝ) ≤ s.p 2240000)
    (hr : ∀ i ∉ Z, R.visit.rep E.order i = i) (f : E.SlotIndex)

variable {k : E.SlotIndex} {d : ℕ} (D : Design W.current k n d)
    (t : FieldIndex n (Fintype.card (Index m)))

theorem exposed_entry {a : Fin m} (ha : a ∈ W.moved)
    {i : Fin g.size} (hi : g.labels a = .inr i) :
    D.extra J.active (f,t) (J.active.atom i) =
      entry (E.D.radius f.1) (slope (Index m) d) (fraction (Index m) n) (unit d)
        (D.sheets.depth f) (D.sheets.data f) t (.inr a) := by
  let x := J.active.mark (J.active.atom i)
  have hm : W.current.q (.inr a) = W.current.q x := by
    have hh := J.same_angle a
    rw [hi] at hh
    exact hh.trans (J.active.member_angle (J.active.mem_atom.mpr rfl))
  have he : edge (W.current.G.scaled f) W.current.q (.inr a) x = 0 := by
    rw [edge,fixed_scaled,hm,sub_self,abs_zero,zero_div,add_zero]
    exact mul_eq_zero_of_right _ (exposed_rep J ha hi)
  have hl := (((D.sheets.valid f).current t.1).lip t.2 (.inr a) x).trans
    (contract_le _ _ _ _)
  rw [he,abs_nonpos_iff,sub_eq_zero] at hl
  change entry (E.D.radius f.1) (slope (Index m) d) (fraction (Index m) n) (unit d)
    (D.sheets.depth f) (D.sheets.data f) t x = _
  unfold entry
  split
  · simp only [measured,prefield,hl]
  · rfl

theorem quiet_entry (hp : W.position = Y.position)
    (he : W.current.G.outside f = Y.current.G.outside f)
    {a : Fin m} {i : Fin g.size} {i' : Fin g'.size}
    (hi : g.labels a = .inr i) (hi' : g'.labels a = .inr i') :
    (W.installed A hz hr).extra J.active (f,t) (J.active.atom i) =
      (Y.installed A hz hr).extra J'.active (f,t) (J'.active.atom i') := by
  have hd := congrFun (W.depth_eq A hz hr Y hz hr) f
  by_cases ha : a ∈ Y.moved
  · rw [exposed_entry J f _ t ha hi,exposed_entry J' f _ t ha hi',hd,
      constant_data J J' A hz hr f hp he]
  · exact same_field J J' _ _ f (fun _ => he) hd t (Subset.refl _) ha hi hi'

theorem same_phase_quiet (hp : W.position = Y.position)
    (he : W.current.G.outside f = Y.current.G.outside f)
    {a : Fin m} {i : Fin g.size} {i' : Fin g'.size}
    (hi : g.labels a = .inr i) (hi' : g'.labels a = .inr i') (u : ℕ)
    (hu : u < count (slope (Index m) (mesh s))
      (BaseField.span (unit (mesh s)) ((W.installed A hz hr).sheets.depth f))
      (W.current.G.factor f) t.1) :
    angles (slope (Index m) (mesh s)) (fraction (Index m) n) (unit (mesh s))
      ((W.installed A hz hr).sheets.depth f) ((W.installed A hz hr).sheets.data f) t
        (lift J.active) u (J.active.atom i) =
    angles (slope (Index m) (mesh s)) (fraction (Index m) n) (unit (mesh s))
      ((Y.installed A hz hr).sheets.depth f) ((Y.installed A hz hr).sheets.data f) t
        (lift J'.active) u (J'.active.atom i') :=
  same_angle _ _ ((W.installed A hz hr).sheets.valid f) ((Y.installed A hz hr).sheets.valid f) t
    (i := J.active.mark (J.active.atom i)) (j := J'.active.mark (J'.active.atom i'))
    rfl (congrFun (W.depth_eq A hz hr Y hz hr) f)
    (quiet_entry J J' A hz hr f t hp he hi hi') u hu

end
end SFM.LiveProgress.Reset.Projection
