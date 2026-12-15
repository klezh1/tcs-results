module

public import SFM.MeasuredSampleVisitStock
public import SFM.PriceTransportRisk

/-!
# Concrete parameters for the price installation

The lattice step and the number of levels match. A bank set up
on one quotient can therefore be used on a later quotient with a
different carrier. A single activation phase is shared by all levels
within each trial.
-/

@[expose] public section
namespace SFM.PriceTransport.Model.Visit

open Finset MeasuredSample RestrictionAudit Repair Repair.Phases.Scores InformationCost
open MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

variable {n m : ℕ} {ι κ Z : Type} [Fintype ι] [Fintype κ] [Fintype Z]
    [DecidableEq ι] [DecidableEq κ] {s : Budget.Scale}
    (B : Model (Fin m) (Fin n) ℕ κ Z) (A : Model (Fin m) (Fin n) ℕ ι Z)
    (U : Finset (Fin m)) (j d : ℕ) (D : ι → ι → ℝ) (C₀ L₀ : ℝ)
    (hg : Mesh.Geometry D A.radii A.fields C₀ L₀)


def standard : Visit B A where
  U := U
  d := j
  c := 1
  E := {A.priority}
  P := 2^d
  K := Fintype.card (Signs Z)*(2*2^d)
  H := n
  m := 2*n
  N := d
  L := Threshold.levels n
  R := 16
  k := Threshold.rounds n
  J := Threshold.rounds n
  B₀ := (overhead n)^256
  r := Threshold.rounds n
  C := 300
  μ := (hg.small_phases d).choose
  D := D
  C₀ := C₀
  L₀ := L₀

local notation "V" => standard B A U j d D C₀ L₀ hg

theorem standard_phases :
    (V).μ.support.card ≤ Mesh.phases_bound (Fintype.card ι) (Fintype.card (Signs Z)) d :=
  (hg.small_phases d).choose_spec.2

include B in
theorem birth_size (hm : m ≤ n) : Fintype.card κ ≤ n :=
  (Fintype.card_le_of_embedding B.pick).trans ((Fintype.card_fin _).le.trans hm)

theorem standard_rate (h : Large s n) (hm : m ≤ n) :
    Rate κ (V).m (V).L (V).J (V).C :=
  Threshold.rate h (birth_size B hm)

theorem standard_valid (h : Large s n) (hm : m ≤ n) (hc : B.Changes A U j)
    (htop : A.top = 2^d) (hstep : A.step = Dyadic.unit d)
    (hphase : perPhase (Fin m) Z d U.card j 1 (Rows.cardinal Z) ≤ n^40) :
    (V).Valid := by
  refine ⟨hc,?_,Threshold.rate h (birth_size A hm),le_rfl,Threshold.calibrations n,
    mem_singleton_self _,htop.le,le_rfl,birth_size B hm,(hg.small_phases d).choose_spec.1,
    Threshold.small h hphase,hg⟩
  change A.step * (Dyadic.size d : ℝ) ≤ 4 * (1 : ℕ)
  rw [hstep,mul_comm,Dyadic.size_unit]
  norm_num

theorem standard_error (h : Large s n) (hsmall : (V).Small (n^40))
    (a : Option (B.Bank d)) : (V).error + (V).exposure a ≤ 1/(4*(n:ℝ)^200) := by
  cases a with
  | none => exact Threshold.aggregate h hsmall.groups hsmall.bankGroups
  | some a =>
    have hx := Threshold.aggregate h hsmall.groups (b := 0) (Nat.zero_le _)
    rw [Nat.cast_zero,zero_mul] at hx
    exact hx

end
end SFM.PriceTransport.Model.Visit
