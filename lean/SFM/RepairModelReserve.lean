module

public import SFM.RepairModelBatch

/-!
# One subpower allowance for the price records

The counts below are integers. They include the level catalogues,
the physical calls and the specified calibration allowance per bin.
The overhead depends on trial and level counts and alphabet sizes,
not on the number of occupied positions or the number of events.
-/

@[expose] public section
namespace SFM.PriceTransport.Model

open Finset MeasuredSample Repair Repair.Phases Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {α β γ ι κ Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [DecidableEq κ] [LinearOrder γ]
    {A : Model α β γ ι Z} {B : Model α β γ κ Z} {Q T R n N D C G P m : ℕ}
    {h : History β} {U : Finset α} {Θ : Finset ℝ}

def reserve (α Z : Type) [Fintype α] [Fintype Z] (N G R C : ℕ) :=
  (R+1) * (N+1) * (Fintype.card (Signs Z)+1) * (C+4) * rate α Z G

theorem initial_allowance (α Z : Type) [Fintype α] [Fintype Z]
    (Q T N G R C : ℕ) :
    (N+1) * (events Z Q T * rate α Z G) + R * ((N+1) * (2 * readerBudget Z)) ≤
      (2*Q+T+1) * reserve α Z N G R C := by
  have hr : 2 * readerBudget Z ≤ rate α Z G := by unfold rate; omega
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left R (Nat.mul_le_mul_left (N+1) hr)) _).trans ?_
  unfold reserve events
  ring_nf
  omega

theorem movement_allowance (α Z : Type) [Fintype α] [Fintype Z]
    (m D N G R C : ℕ) :
    R * perPhase α Z N m D C G ≤ (m*(D+1)+1) * reserve α Z N G R C := by
  unfold reserve perPhase motionCount
  ring_nf
  omega

def initialTotal (A : Model α β γ ι Z) (N G : ℕ) (Θ : Finset ℝ) (h : History β) :=
  (fresh h (A.initialBook N)).length + A.namesCharge N G +
    (fresh (extend h (A.initialBook N)) (A.phaseBooks N Θ)).length

theorem install_bound (ha : A.Plateaus T) (hsize : Θ.card ≤ R)
    (ho : reserve α Z N G R C ≤ P) (h : History β) :
    A.initialTotal N G Θ h ≤ (2*(univ.image A.old).card+T+1)*P := by
  have h₀ := initial_lookup (A := A) (N := N) (extend_contains h _) Θ
  refine (Nat.add_le_add
    ((Nat.add_le_add_right (fresh_card _ _) _).trans (install_cost ha N G))
    (h₀.trans (Nat.mul_le_mul_right _ hsize))).trans ?_
  exact (initial_allowance α Z _ _ _ _ _ C).trans (Nat.mul_le_mul_left _ ho)

theorem Changes.bound (hm : B.Changes A U D) (hr : ∀ t ∈ Θ, 0 ≤ t ∧ t ≤ 1)
    (hc : A.step * (2^N : ℕ) ≤ 4 * C) (hp : B.initialBook N ⊆ h.toFinset)
    (hsize : Θ.card ≤ R) (ho : reserve α Z N G R C ≤ P) :
    (fresh h (A.phaseBooks N Θ)).length + B.allCharges A U N G Θ ≤
      (U.card * (D+1)+1) * P :=
  (hm.all hr hc hp G).trans ((Nat.mul_le_mul_right _ hsize).trans
    ((movement_allowance α Z _ _ _ _ _ _).trans (Nat.mul_le_mul_left _ ho)))

variable {Y : Type} {decoder : Decoder β Y} {goal : Goal β Y} {q b : ℕ}

theorem initial_timed (ha : A.Plateaus T) (hr : ∀ t ∈ Θ, 0 ≤ t ∧ t ≤ 1)
    (hsize : Θ.card ≤ R) (ho : reserve α Z N G R C ≤ P)
    (hv : ∀ l : History β, h ⊆ l → A.initialBook N ⊆ l.toFinset →
      (∀ t ∈ Θ, ∀ n ≤ N, A.Ready n t l) →
      Timed l (q + A.namesCharge N G) b decoder goal) :
    Timed h (q + (2*(univ.image A.old).card + T + 1)*P) b decoder goal := by
  let x := A.initialBook N
  let y := A.phaseBooks N Θ
  let k := extend h x
  have hh : h ⊆ k := fun _ hx => mem_extend.mpr (Or.inr hx)
  have hl : k ⊆ extend k y := fun _ hx => mem_extend.mpr (Or.inr hx)
  have hx : x ⊆ (extend k y).toFinset :=
    fun _ ha => List.mem_toFinset.mpr (hl (mem_extend.mpr (Or.inl ha)))
  have hready := simultaneous_ready (A := A) hr (extend_contains k y)
  have ht := timed_batch x (timed_batch y (hv _ (fun _ hu => hl (hh hu)) hx hready))
  refine ht.mono ?_ le_rfl
  have hc := install_bound ha hsize ho h
  change (fresh h x).length + A.namesCharge N G + (fresh k y).length ≤ _ at hc
  change q + A.namesCharge N G + (fresh k y).length + (fresh h x).length ≤ _
  omega

end
end SFM.PriceTransport.Model
