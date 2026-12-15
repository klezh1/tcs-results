module

public import SFM.FrozenBank
public import SFM.FiniteMenuFoldStock

/-!
# Quiet visits and the labels of the current quotient

The temporary ground need not choose identical names at the two
visits. Its fixed coordinates are determined by their physical
positions. For live coordinates, an exposed atom's representative
is at reset distance zero from its birth label. An unexposed atom
keeps the same birth representative.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch BaseField Repair.Dyadic
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')

include J in
theorem pinned_iff {i : Fin m} {b : Bool} :
    g.labels i = .inl b ↔ W.position i = if b then size (mesh s) else 0 := by
  refine ⟨J.pin_pos,?_⟩
  intro hp
  cases h : g.labels i with
  | inl c =>
    rw [J.pin_pos h] at hp
    have hn := (size_pos (mesh s)).ne'
    cases b <;> cases c <;> simp_all only [Bool.false_eq_true,↓reduceIte,Ne.symm hn]
  | inr j =>
    rw [J.pos_eq (Projection.label_iff.mpr h)] at hp
    have ht := J.interior j
    cases b
    · exact ((ht.1.ne') hp).elim
    · exact ((ht.2.ne) hp).elim

include J J' in
theorem pinned_same (hp : W.position = Y.position) (a : Fin m) (b : Bool) :
    g.labels a = .inl b ↔ g'.labels a = .inl b := by
  rw [pinned_iff J,pinned_iff J',hp]

theorem exposed_rep {a : Fin m} (ha : a ∈ W.moved) {i : Fin g.size}
    (hi : g.labels a = .inr i) :
    R.visit.raw (.inr a) (J.active.mark (J.active.atom i)) = 0 := by
  have he : T.visit.raw (.inr a) (J.active.vertex i) = 0 := by
    have hv : T.visit.raw (.inr a) (g.origin (g.labels a)) = 0 := J.same (.inr a)
    rw [hi] at hv
    exact hv
  have ht : W.current.tag (J.active.vertex i) = none := by
    by_contra hm
    have hv := J.single _ (W.current.tag_free hm)
      (by rw [J.naming.low];exact Sum.inr_ne_inl)
      (by rw [J.naming.high];exact Sum.inr_ne_inl)
      _ ((T.visit.raw_pseudo.symm _ _).trans he)
    exact not_exposed hm (hv ▸ (mem_filter.mp ha).2)
  rw [singleton J.active i ht]
  exact (W.current.gap_zero _ _).mp he

theorem exposed_raw {k : E.SlotIndex} {d : ℕ} (D : Design W.current k n d)
    {a : Fin m} (ha : a ∈ W.moved) {i : Fin g.size} (hi : g.labels a = .inr i)
    (j : Fin (d+1)) (z : RampSlot (Fintype.card (Index m))) :
    (D.bank j).raw z (lift J.active (J.active.atom i)) = (D.bank j).raw z (.inr a) := by
  have hb : W.current.G.base (.inr a) (lift J.active (J.active.atom i)) = 0 :=
    W.current.coeff.equal_base _ _ _ (exposed_rep J ha hi)
  have h := (D.bank j).raw_lip (s.nn 64) z (.inr a) (lift J.active (J.active.atom i))
  rw [hb,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h.symm

theorem quiet_raw {k k' : E.SlotIndex} {d : ℕ} (D : Design W.current k n d)
    (D' : Design Y.current k' n d) (hZ : Z = Z')
    (hb : ∀ j z i, (D.bank j).raw z i = (D'.bank j).raw z i)
    {a : Fin m} {i : Fin g.size} {i' : Fin g'.size}
    (hi : g.labels a = .inr i) (hi' : g'.labels a = .inr i')
    (j : Fin (d+1)) (z : RampSlot (Fintype.card (Index m))) :
    (D.bank j).raw z (lift J.active (J.active.atom i)) =
      (D'.bank j).raw z (lift J'.active (J'.active.atom i')) := by
  subst Z'
  by_cases ha : a ∈ Y.moved
  · rw [exposed_raw J D ha hi,exposed_raw J' D' ha hi',hb]
  change (D.bank j).raw z (J.active.mark _) = (D'.bank j).raw z (J'.active.mark _)
  rw [stable_mark J J' (Subset.refl _) ha hi hi',hb]

end
end SFM.LiveProgress.Reset.Projection
