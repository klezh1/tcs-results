module

public import SFM.CenterUpdateProjection

/-!
# Integer coordinates for the projected quotient

The unrounded score is converted to a mesh index on all birth
coordinates. Equality on contracted classes follows from equality of
the rounded values and strict monotonicity of the ticks. Live indices
are strictly interior by the dummy-radius floor.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch
open Finset Budget RestrictionAudit Repair.Dyadic
open scoped Classical
noncomputable section

variable {L Ω : Type*} [Fintype L] [Fintype Ω] {s : Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m}

def Watch.position (W : E.Watch R T Z) (i : Fin m) :=
  index (mesh s) (W.current.score (.inr i))

theorem Watch.physical (W : E.Watch R T Z) (i : Fin m) :
    (W.position i : ℝ) * unit (mesh s) = W.current.q (.inr i) :=
  (zero_add _).symm

theorem Watch.bounded (W : E.Watch R T Z) (i : Fin m) : W.position i ≤ size (mesh s) :=
  index_le _ (W.current.score_range _).2

namespace Projection
variable (J : Projection W g)

def label (g : Ground m) (i : Fin m) : Option (Fin g.size) :=
  (g.labels i).elim (fun _ => none) some

def source (g : Ground m) : Fin g.size ↪ Fin m := ⟨g.rep,g.rep_injective⟩

def rekey (g : Ground m) (i : Fin m) : Fin m :=
  (label g i).elim i g.rep

theorem selected (g : Ground m) (i : Fin g.size) : label g (source g i) = some i := by
  simp [source,label,g.valid]

theorem rekey_eq {i : Fin m} {j : Fin g.size} (h : label g i = some j) :
    rekey g i = source g j := by simp [rekey,h,source]

theorem label_iff {i : Fin m} {j : Fin g.size} :
    label g i = some j ↔ g.labels i = .inr j := by
  unfold label
  cases g.labels i <;> simp

include J

theorem off {i : Fin m} (h : (.inr i : Index m) ∉ Z) : rekey g i = i := by
  have he : g.origin (g.labels i) = .inr i :=
    J.single _ h (by rw [J.naming.low];simp) (by rw [J.naming.high];simp) _ (J.same (.inr i))
  unfold rekey label
  cases hv : g.labels i with
  | inl _ => rfl
  | inr j =>
    rw [hv] at he
    exact Sum.inr.inj he

theorem pos_eq {i : Fin m} {j : Fin g.size} (h : label g i = some j) :
    W.position i = W.position (g.rep j) := by
  have he := J.same_angle i
  rw [label_iff.mp h] at he
  exact (Folds.tick_increasing 0 (unit_pos (mesh s))).injective he

theorem pins : W.current.q (.inl false) = 0 ∧ W.current.q (.inl true) = 1 := by
  have hl : W.current.score W.current.lo = 0 :=
    (W.current.tag_none (fun h => (W.current.live_treated h).1.ne'
      W.current.bits.retained.1)).trans ((W.current.trial.fixed _ W.current.free₀).trans
        W.current.bits₀.ordinary.1)
  have hh : W.current.score W.current.hi = 1 :=
    (W.current.tag_none (fun h => (W.current.live_treated h).2.ne
      W.current.bits.retained.2)).trans ((W.current.trial.fixed _ W.current.free₁).trans
        W.current.bits₀.ordinary.2)
  rw [← J.naming.low,← J.naming.high]
  change point (mesh s) (W.current.score W.current.lo) = 0 ∧
    point (mesh s) (W.current.score W.current.hi) = 1
  rw [hl,hh,point_zero,point_one]
  trivial

theorem pin_pos {i : Fin m} {b : Bool} (h : g.labels i = .inl b) :
    W.position i = if b then size (mesh s) else 0 := by
  have he := J.same_angle i
  rw [h] at he
  apply (Folds.tick_increasing 0 (unit_pos (mesh s))).injective
  cases b
  · exact he.trans (J.pins.1.trans (by simp [Folds.tick]))
  · exact he.trans (J.pins.2.trans (by simp [Folds.tick,size_unit]))

theorem interior (i : Fin g.size) :
    0 < W.position (g.rep i) ∧ W.position (g.rep i) < size (mesh s) := by
  have hp := (s.positive _).trans_le (W.current.radius_floor (J.live i))
  unfold radius at hp
  rw [← W.physical] at hp
  constructor
  · apply Nat.pos_of_ne_zero
    intro he
    rw [he,Nat.cast_zero,zero_mul] at hp
    norm_num at hp
  · apply lt_of_le_of_ne (W.bounded _)
    intro he
    rw [he,size_unit] at hp
    norm_num at hp

end Projection
end
end SFM.CenterUpdate.Host.Epoch
