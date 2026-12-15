module

public import SFM.CenterUpdateHistory

/-!
# Repairing small and large alphabets

When the current alphabet is smaller than the transition-overhead
allowance, all keys may change. The true moves still obey their
usual jump bound. Each coordinate then gets a separate trace interval.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Watch
open Finset Budget RestrictionAudit Repair
open scoped Classical
noncomputable section

variable {L Ω K : Type} [Fintype L] [Fintype Ω] {s : Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    (W : E.Watch R T Z) (Y : E.Watch R' T' Z')

def touch := if s.p 2240064 ≤ Fintype.card (Index m) then W.moved else univ

def charges (_W : E.Watch R T Z) := if s.p 2240064 ≤ Fintype.card (Index m) then Z else univ

theorem off_touch {i : Fin m} (h : i ∉ W.touch) :
    s.p 2240064 ≤ Fintype.card (Index m) ∧ i ∉ W.moved := by
  unfold touch at h
  split at h
  · exact ⟨by assumption,h⟩
  · exact (h (mem_univ _)).elim

theorem touch_bound (hz : (Z.card : ℝ) ≤ s.p 2240000) : (W.touch.card : ℝ) ≤ s.p 2944000 := by
  unfold touch
  split
  · exact W.moved_bound hz
  · rename_i h
    have hf : Fintype.card (Fin m) ≤ Fintype.card (Index m) :=
      Fintype.card_le_of_injective Sum.inr Sum.inr_injective
    rw [card_univ]
    exact ((Nat.cast_le.mpr hf).trans (le_of_not_ge h)).trans (s.mono (by decide))

theorem charges_bound (hz : (Z.card : ℝ) ≤ s.p 2240000) :
    (W.charges.card : ℝ) ≤ s.p 2240064 := by
  unfold charges
  split
  · exact hz.trans (s.mono (by decide))
  · rw [card_univ]
    exact le_of_not_ge (by assumption)

theorem step (hZ : Z ⊆ Z') (i : Fin m) :
    displacement (W.position i) (Y.position i) ≤ jumpCap s := by
  by_cases hi : i ∈ Y.moved
  · obtain ⟨_,_,h⟩ := W.motion Y hZ (x := ⟨W.position,fun _ => ()⟩)
      (y := ⟨Y.position,fun _ => ()⟩) (A := 0) (B := 0) (C := 0) (D := 0)
      rfl rfl (fun _ _ => rfl)
    exact h.step _ hi
  · rw [(W.unexposed Y hZ hi).1]
    simp [displacement]

theorem motion_touch (hZ : Z ⊆ Z') {x y : Layout (Fin m) K}
    (hx : x.pos = W.position) (hy : y.pos = Y.position)
    (he : ∀ i ∉ Y.touch, x.key i = y.key i) {A B C D : ℕ} :
    ∃ a b, Program.Motion ⟨Y.touch.card,Y.charges.card,jumpCap s,A,B,C,D⟩
      x y Y.touch Y.charges a b := by
  unfold touch charges at *
  split_ifs at * with hh
  · exact W.motion Y hZ hx hy he
  · have hstep (i : Fin m) : displacement (x.pos i) (y.pos i) ≤ jumpCap s := by
      rw [hx,hy]
      exact W.step Y hZ i
    refine ⟨Sum.elim (fun _ => 0) x.pos,Sum.elim (fun _ => 0) y.pos,
      fun i hi => (hi (mem_univ i)).elim,le_rfl,le_rfl,fun i _ => hstep i,?_,?_⟩
    · intro k hk
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hk
      exact mem_biUnion.mpr ⟨.inr i,mem_univ _,hi⟩
    · rintro (_|i) _
      · simp [displacement]
      · exact hstep i

end
end SFM.CenterUpdate.Host.Epoch.Watch
