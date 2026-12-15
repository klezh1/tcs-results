module

public import SFM.RepairPeaks
public import SFM.RepairAnchor

/-!
# The three kinds of field at a concrete bank installation

The coordinate field is a function of the position. Primary fields
are two-valued away from their single clipped transition. Auxiliary
fields vanish away from exposed labels. A primary exception uses
one representative from the original alphabet, independently of
the number of labels in its atom.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection

open Finset Budget RestrictionAudit Repair Repair.Dyadic Repair.Phases
open PriceTransport LiveProgress LiveProgress.Reset MeasuredSample BaseField
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale}
    {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row}
    {Z : Finset (Index m)} {W : E.Watch R T Z} {g : Ground m} (J : Projection W g)
    {k : E.SlotIndex} (D : Design W.current k n (mesh s)) (ρ : Labels (Fin n) (Fin m))

def exceptionCap (s : Scale) (m : ℕ) :=
  ⌊(2 * (BaseField.bins (Fintype.card (Index m)) : ℝ) * (Fintype.card (Index m) : ℝ)) / s.p 64⌋₊

def cap (W : E.Watch R T Z) := max W.moved.card (exceptionCap s m)

theorem coordinate_profile :
    Model.Profile W.position ((J.model D ρ).birth (.inl none)) (cap W) := by
  refine ⟨fun _ => 0,fun t => t * unit (mesh s) / 16,∅,by simp,?_⟩
  intro a
  change (J.destination a).elim 0 (D.both J.active (.inl none)) = 0 ∨ _
  cases he : J.destination a with
  | none => exact .inl rfl
  | some i =>
    refine .inr (.inl ?_)
    change (J.destination a).elim 0 (D.both J.active (.inl none)) = _
    rw [he]
    change W.current.q (.inr (J.delegate i)) / 16 =
      (W.position a : ℝ) * unit (mesh s) / 16
    rw [J.at_position he]
    exact congrArg (· / 16) (W.physical (J.delegate i)).symm

theorem ramp_profile (j : Fin (mesh s+1)) (z : RampSlot (Fintype.card (Index m))) :
    Model.Profile W.position ((J.model D ρ).birth (.inl (some (j,z)))) (cap W) := by
  let u := unit (mesh s)
  let v := BaseField.span u j.val
  let r := (D.bank j).raw z
  let M := univ.filter (fun i => 0 < r i ∧ r i < v)
  let a := fun i => roundRamp (plateau (mesh s)) u j.val (r i)
  let p : Index m → ℕ := Sum.elim (fun _ => 0) W.position
  have hv : 0 < v := span_pos (unit_pos _) _
  have hc : M.card ≤ exceptionCap s m := by
    apply Nat.le_floor
    rw [le_div_iff₀ (s.positive _),mul_comm]
    exact (D.bank j).raw_sparse hv.le (s.positive _) z
  refine ⟨fun _ => 0,fun _ => v,M.image (fun i => (p i,a i)),
    card_image_le.trans (hc.trans (le_max_right _ _)),?_⟩
  intro i
  change (J.destination i).elim 0 (D.both J.active (.inl (some (j,z)))) = 0 ∨ _
  cases he : J.destination i with
  | none => exact .inl rfl
  | some l =>
    let x := J.active.mark l
    have he' : (J.model D ρ).birth (.inl (some (j,z))) i = a x := by
      change (J.destination i).elim 0 _ = _
      rw [he]
      rfl
    have hx : p x = W.position i := (J.at_position he).symm
    have hb : 0 ≤ r x ∧ r x ≤ v := (D.bank j).raw_range hv.le z x
    have hv' := ramp_endpoints (plateau_lt (mesh s)) (unit_pos (mesh s)) j.val
    by_cases hlo : r x = 0
    · left
      change a x = 0
      unfold a
      rw [hlo]
      exact hv'.1
    by_cases hhi : r x = v
    · right
      left
      rw [he']
      unfold a
      rw [hhi]
      exact hv'.2
    refine .inr (.inr (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hb.1.lt_of_ne
      (Ne.symm hlo),hb.2.lt_of_ne hhi⟩,?_⟩))
    rw [he',hx]

theorem auxiliary_profile (hk : s.p (-960000) < W.current.G.factor k)
    (u : Sparse.Slot (Fintype.card (Index m))) :
    Model.Profile W.position ((J.model D ρ).birth (.inr u)) (cap W) := by
  let F := (J.model D ρ).birth (.inr u)
  refine ⟨fun _ => 0,fun _ => 0,W.moved.image (fun a => (W.position a,F a)),
    card_image_le.trans (le_max_left _ _),?_⟩
  intro i
  by_cases hi : i ∈ W.moved
  · exact .inr (.inr (mem_image.mpr ⟨_,hi,rfl⟩))
  obtain ⟨x,hx⟩ := J.present hi
  left
  change J.values (D.both _) _ _ = 0
  simp only [values,destination,label_iff.mpr hx,Option.map_some,Option.elim_some]
  exact LiveProgress.Reset.Projection.auxiliary J D hk hi hx u

theorem peaks (hk : s.p (-960000) < W.current.G.factor k) :
    (J.model D ρ).Peaks (cap W) := by
  rintro ((_ | ⟨j,z⟩) | u)
  · exact J.coordinate_profile D ρ
  · exact J.ramp_profile D ρ j z
  · exact J.auxiliary_profile D ρ hk u

end
end SFM.CenterUpdate.Host.Epoch.Projection
