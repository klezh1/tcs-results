module

public import SFM.CenterUpdateLattice

/-!
# Physical motion on the real birth coordinates

The mesh data structures store one point per real birth coordinate.
The two fixed bits participate in the geometry but never in the
moved set. An off-exposure key may depend on the tag and unrounded
position because those quantities are unchanged there.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Watch
open Finset Budget RestrictionAudit Repair Repair.Dyadic
open scoped Classical
noncomputable section

variable {L Ω K : Type*} [Fintype L] [Fintype Ω] {s : Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    (W : E.Watch R T Z) (Y : E.Watch R' T' Z')

def moved (_W : E.Watch R T Z) := univ.filter fun i : Fin m =>
  (.inr i : Index m) ∈ E.line.intervals.exposed Z (s.p (-31360000))

theorem moved_bound (hz : (Z.card : ℝ) ≤ s.p 2240000) :
    ((W.moved).card : ℝ) ≤ s.p 2944000 := by
  refine le_trans ?_ (E.line.intervals.exposure_scaled s
    (s.mono (by decide)) (s.mono (by decide)) E.labels hz)
  apply Nat.cast_le.mpr
  exact card_le_card_of_injOn (fun i : Fin m => (.inr i : Index m))
    (fun _ hi => (mem_filter.mp hi).2) (fun _ _ _ _ h => Sum.inr.inj h)

theorem sites_bound (hz : (Z.card : ℝ) ≤ s.p 2240000) :
    ((univ.image W.position).card : ℝ) ≤ 863 * s.p 31999680 := by
  have he : (univ.image W.position).image (Folds.tick 0 (unit (mesh s))) ⊆
      univ.image W.current.q := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨.inr j,mem_univ _,rfl⟩
  have hh := card_le_card he
  rw [card_image_of_injective _ (Folds.tick_increasing 0 (unit_pos _)).injective] at hh
  exact (Nat.cast_le.mpr hh).trans (W.sites hz)

theorem unexposed (hZ : Z ⊆ Z') {i : Fin m} (hi : i ∉ Y.moved) :
    W.position i = Y.position i ∧
      W.current.tag (.inr i) = Y.current.tag (.inr i) ∧
      W.current.c (.inr i) = Y.current.c (.inr i) ∧ (.inr i : Index m) ∉ Z' := by
  have hm : (.inr i : Index m) ∉ E.line.intervals.exposed Z' (s.p (-31360000)) :=
    fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have h₀ := E.line.intervals.outside hZ W.current.trial Y.current.trial
    (rep := id) (rep' := id) (fun _ _ => rfl) (fun _ _ => rfl) (round s).toReal hm
  exact ⟨(Folds.tick_increasing 0 (unit_pos (mesh s))).injective h₀.1,
    congrArg Prod.fst h₀.2,congrArg (fun p => p.2.1) h₀.2,
    fun h => hm (E.line.intervals.exposed_iff.mpr (Or.inl h))⟩

theorem motion (hZ : Z ⊆ Z') {x y : Layout (Fin m) K}
    (hx : x.pos = W.position) (hy : y.pos = Y.position)
    (he : ∀ i ∉ Y.moved, x.key i = y.key i) {A B C D : ℕ} :
    ∃ a b, Program.Motion ⟨Y.moved.card, Z'.card, jumpCap s, A, B, C, D⟩ x y Y.moved Z' a b := by
  have hh : s.p (-32000384) ≤ 128 * unit (mesh s) :=
    (Repair.Dyadic.choose s).choose_spec.subdivisions (b := 0) (by decide)
  have hf : ∀ x, 0 ≤ x → x ≤ 1 → |(round s).toReal x - x| ≤ s.p (-32000383) :=
    (round s).close
  refine motion_of_keys (o := 0) (fun i => W.current.q (.inr i))
    (fun i => Y.current.q (.inr i)) (by rw [hx]; intro; rfl) (by rw [hy]; intro; rfl)
    le_rfl le_rfl (unit_pos _) (jump_interval hh) E.first.p ?_ ?_ ?_
  · intro i hi
    refine ⟨?_,he i hi⟩
    exact congrArg (Folds.tick 0 (unit (mesh s))) (W.unexposed Y hZ hi).1
  · intro i hi
    exact E.line.intervals.changed (rep := id) (rep' := id) (s.mono (by decide))
      hZ W.current.trial Y.current.trial (fun _ _ => rfl) (fun _ _ => rfl)
      hf (s.mono (by decide)) (.inr i) (Or.inl hi)
  · intro i hi _
    exact E.line.intervals.exposed_near (s.mono (by decide)) W.current.trial
      hf (s.mono (by decide)) (mem_filter.mp hi).2

end
end SFM.CenterUpdate.Host.Epoch.Watch
