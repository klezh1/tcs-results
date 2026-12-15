module

public import SFM.CenterUpdateIdentity
public import SFM.LiveProgressPersistence

/-!
# The local information needed to reuse a comparison window

The original birth labels remain the common name space even when
the current contraction changes. The address of a surviving atom is
the birth label of its delegate. The special endpoint convention on
a prefix accounts for pinned bits at either extreme.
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

def within (a b q : ℝ) := a ≤ q ∧ q < b

def precedes (b q : ℝ) := q = 1 ∨ (0 < q ∧ b ≤ q)

def routeCode (x : Fin m) := (J.destination x).map J.delegate

structure Clean (a b : ℝ) : Prop where
  same : ∀ x : Fin m, within a b (W.current.q (.inr x)) ∨ within a b (Y.current.q (.inr x)) →
    W.current.q (.inr x) = Y.current.q (.inr x) ∧ routeCode J x = routeCode J' x
  above : ∀ x : Fin m,
    precedes b (W.current.q (.inr x)) ↔ precedes b (Y.current.q (.inr x))

theorem routeCode_delegate (i : J.active.Index) :
    routeCode J (J.delegate i) = some (J.delegate i) := by
  rw [routeCode,J.maps_delegate,Option.map_some]

theorem delegate_q (i : J.active.Index) :
    W.current.q (.inr (J.delegate i)) = J.active.angular i := rfl

theorem code_position {x y : Fin m} (hc : routeCode J x = some y) :
    W.current.q (.inr x) = W.current.q (.inr y) := by
  obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [← W.physical,← W.physical,J.at_position hi]
  rfl

theorem same_slot {x : Fin m} (he : W.position x = Y.position x) :
    W.current.q (.inr x) = Y.current.q (.inr x) := by
  rw [← W.physical,← Y.physical,he]

include J in
theorem labelled {x : Fin m} (hx : (.inr x : Index m) ∉ Z) :
    ∃ i, g.labels x = .inr i := by
  have he : g.origin (g.labels x) = .inr x :=
    J.single _ hx (by rw [J.naming.low]; simp) (by rw [J.naming.high]; simp) _ (J.same (.inr x))
  cases ht : g.labels x with
  | inl u => rw [ht] at he; cases he
  | inr i => exact ⟨i,rfl⟩

theorem unmoved_code (hZ : Z ⊆ Z') {x : Fin m} (hx : x ∉ Y.moved) :
    W.current.q (.inr x) = Y.current.q (.inr x) ∧ routeCode J x = routeCode J' x := by
  have he := W.unexposed Y hZ hx
  obtain ⟨i,hi⟩ := labelled J (fun h => he.2.2.2 (hZ h))
  obtain ⟨j,hj⟩ := labelled J' he.2.2.2
  refine ⟨same_slot he.1,?_⟩
  have hh : J.delegate (J.active.atom i) = J'.delegate (J'.active.atom j) :=
    Sum.inr.inj (show (.inr (J.delegate (J.active.atom i)) : Index m) =
      .inr (J'.delegate (J'.active.atom j)) from stable_mark J J' hZ hx hi hj)
  simp only [routeCode,Projection.destination,Projection.label_iff.mpr hi,
    Projection.label_iff.mpr hj,Option.map_some,hh]

theorem clean (hZ : Z ⊆ Z') (ha : a ≤ 1) (hb : 0 < b) (hab : a ≤ b)
    (hc : ∀ x ∈ Y.moved, (W.current.q (.inr x) < a ∧ Y.current.q (.inr x) < a) ∨
      (b ≤ W.current.q (.inr x) ∧ b ≤ Y.current.q (.inr x))) :
    Clean J J' a b := by
  constructor
  · intro x hx
    apply unmoved_code J J' hZ
    intro hm
    rcases hc x hm with ⟨h,h'⟩|⟨h,h'⟩
    · exact hx.elim (fun hi => h.not_ge hi.1) (fun hi => h'.not_ge hi.1)
    · exact hx.elim (fun hi => hi.2.not_ge h) (fun hi => hi.2.not_ge h')
  · intro x
    by_cases hm : x ∈ Y.moved
    · rcases hc x hm with ⟨h,h'⟩|⟨h,h'⟩
      · have hn {z : ℝ} (hz : z < a) : ¬precedes b z :=
          fun hh => hh.elim ((hz.trans_le ha).ne) (fun p => (hz.trans_le hab).not_ge p.2)
        exact iff_of_false (hn h) (hn h')
      · exact iff_of_true (.inr ⟨hb.trans_le h,h⟩) (.inr ⟨hb.trans_le h',h'⟩)
    · rw [(unmoved_code J J' hZ hm).1]

theorem quiet_clean {Y : E.Watch R T' Z'} (J' : Projection Y g')
    (hZ : Z = Z') (hp : W.position = Y.position) (hg : g = g') (a b : ℝ) :
    Clean J J' a b := by
  constructor
  · intro x _
    refine ⟨same_slot (congrFun hp x),?_⟩
    rw [routeCode,routeCode,← target_identity J J' hZ hp,Option.map_map]
    exact congrArg (fun f => (J.destination x).map f)
      (funext (delegate_identity J J' hZ hp hg))
  · intro x
    rw [same_slot (congrFun hp x)]

end
end SFM.LiveProgress.Reset.Projection
