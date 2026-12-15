module

public import SFM.FiniteMenuLeaves
public import SFM.FiniteMenuOptIn

/-!
# Including scalar outputs of all pilot programs

A sign list used by a program need not contain the scalar expressions it
returns. Fix the canonical local program first and add every possible
output form, including unused branches. Projection then takes place
before the arithmetic and grid closures of the global menu.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels
open scoped Classical
noncomputable section

namespace PilotForms

open MeasuredSample SampleGrid Bucket

variable {α δ : Type} [Fintype α] [DecidableEq α] [LinearOrder δ]
  {L R k j N : ℕ}

def chosen (s : Pilot.Order α) (hs : Fintype.card α ≤ 2 ^ L) (R k j : ℕ) :
    Strategy (Pilot.stock α L R k j) (report α (Mark α)) [] (pilotCost L R k j)
      (Pilot.signals α L R k j) :=
  (Pilot.available s hs (R := R) (k := k) (J := j) (Subset.refl _) []).choose

theorem law (s : α ↪ δ) (hs : Fintype.card α ≤ 2 ^ L) (R k j : ℕ) :
    Pilot.Law (chosen (Pilot.order s) hs R k j) s L R k j := by
  unfold Pilot.Law
  rw [← Pilot.pilot_order s]
  exact (Pilot.available (Pilot.order s) hs (R := R) (k := k) (J := j)
    (Subset.refl _) []).choose_spec

def scalar (α : Type) [Fintype α] : (report α (Mark α)).Code → Form (Finset α) :=
  fun c => c.1

def emitted (α : Type) [Fintype α] [DecidableEq α] (L R k j : ℕ) : Forms α :=
  if hs : Fintype.card α ≤ 2 ^ L then
    univ.biUnion fun s : Pilot.Order α => replyForms (scalar α) (chosen s hs R k j)
  else ∅

def pool (α : Type) [Fintype α] [DecidableEq α] (N : ℕ) : Forms α :=
  univ.biUnion fun t : Pilot.Parameters N N N N =>
    emitted α t.1 t.2.1 t.2.2.1 t.2.2.2

theorem outputs (s : Pilot.Order α) (hs : Fintype.card α ≤ 2 ^ L)
    (hl : L ≤ N) (hr : R ≤ N) (hk : k ≤ N) (hj : j ≤ N) :
    replyForms (scalar α) (chosen s hs R k j) ⊆ pool α N := by
  intro a ha
  let t : Pilot.Parameters N N N N := (⟨L,by omega⟩,⟨R,by omega⟩,⟨k,by omega⟩,⟨j,by omega⟩)
  refine mem_biUnion.mpr ⟨t,mem_univ _,?_⟩
  change a ∈ emitted α L R k j
  rw [emitted, dite_eq_left hs]
  exact mem_biUnion.mpr ⟨s,mem_univ _,ha⟩

end PilotForms

namespace Global

open Catalogue

variable {n m : ℕ} (P : Global n)

def withPilots : Global n :=
  { P with
    extra := P.extra ∪ PilotForms.pool (Fin n) P.bound
    minors := fun k => P.minors k ∪ PilotForms.pool (Fin k.val) P.bound }

theorem pilot_outputs : PilotForms.pool (Fin n) P.bound ⊆ P.withPilots.measured :=
  subset_union_right.trans P.withPilots.extra_in

theorem minor_outputs (hm : m ≤ n) :
    projections (Addr n) (PilotForms.pool (Fin m) P.bound) ⊆ P.withPilots.measured := by
  let k : Fin (n+1) := ⟨m, Nat.lt_succ_of_le hm⟩
  have h : PilotForms.pool (Fin m) P.bound ⊆ P.withPilots.minors k := subset_union_right
  exact (projections_mono h).trans
    ((gather_subset P.withPilots.minors k).trans P.withPilots.minors_in)

theorem extras_retained : P.extra ⊆ P.withPilots.extra := subset_union_left

theorem minors_retained (k : Fin (n+1)) : P.minors k ⊆ P.withPilots.minors k :=
  subset_union_left

end Global
end
end SFM.FiniteMenu
