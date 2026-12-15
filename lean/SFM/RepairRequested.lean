module

public import SFM.RepairModelReserve

/-!
# Calibration of both endpoint bins at installation

A newly installed model can receive phase requests straight away.
For each such request we retain the entire interior catalogue, and
pay the calibration charge for the two boundary bins in addition to
the physical endpoint reads.
-/

@[expose] public section
namespace SFM.PriceTransport.Model

open Finset MeasuredSample Repair Repair.Phases Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {α β γ ι Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [LinearOrder γ]
    {A : Model α β γ ι Z} {T R N C G P : ℕ} {h : History β} {Θ : Finset ℝ}

theorem boundary_charges (A : Model α β γ ι Z) (N G : ℕ) (Θ : Finset ℝ) :
    A.allCharges A ∅ N G Θ ≤ Θ.card * ((N+1)*(2*G)) := by
  suffices hh : ∀ t ∈ Θ, A.phaseCharge A ∅ N G t ≤ (N+1)*(2*G) by
    simpa only [allCharges,nsmul_eq_mul,Nat.cast_id] using sum_le_card_nsmul Θ _ _ hh
  intro t _
  have he (n : ℕ) (_ : n ∈ range (N+1)) :
      (A.traces A ∅ n t).card * G ≤ 2*G := by
    refine Nat.mul_le_mul_right G ?_
    simp only [traces,Bins.dirty,touched,biUnion_empty,empty_union]
    exact (card_insert_le _ _).trans_eq (by rw [card_singleton])
  simpa only [phaseCharge,card_range,nsmul_eq_mul,Nat.cast_id] using
    sum_le_card_nsmul (range (N+1)) _ _ he

theorem initial_requested (ha : A.Plateaus T) (hsize : Θ.card ≤ R)
    (ho : reserve α Z N G R C ≤ P) (h : History β) :
    A.initialTotal N G Θ h + A.allCharges A ∅ N G Θ ≤
      (2*(univ.image A.old).card+T+1)*P := by
  have h₀ := initial_lookup (A := A) (N := N) (extend_contains h _) Θ
  have hr : 2 * readerBudget Z + 2 * G ≤ rate α Z G := by unfold rate; omega
  have hb := Nat.add_le_add h₀ (boundary_charges A N G Θ)
  rw [← Nat.mul_add,← Nat.mul_add] at hb
  have hb' := hb.trans (Nat.mul_le_mul hsize (Nat.mul_le_mul_left (N+1) hr))
  unfold initialTotal
  rw [Nat.add_assoc]
  refine (Nat.add_le_add
    ((Nat.add_le_add_right (fresh_card _ _) _).trans (install_cost ha N G)) hb').trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left _ ho)
  unfold reserve events
  ring_nf
  omega

variable {Y : Type} {decoder : Decoder β Y} {goal : Goal β Y} {q b : ℕ}

theorem requested_timed (ha : A.Plateaus T) (hr : ∀ t ∈ Θ, 0 ≤ t ∧ t ≤ 1)
    (hsize : Θ.card ≤ R) (ho : reserve α Z N G R C ≤ P)
    (hv : ∀ l : History β, h ⊆ l → A.initialBook N ⊆ l.toFinset →
      (∀ t ∈ Θ, ∀ n ≤ N, A.Ready n t l) →
      Timed l (q + A.namesCharge N G + A.allCharges A ∅ N G Θ) b decoder goal) :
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
  have hc := initial_requested ha hsize ho h
  unfold initialTotal at hc
  exact (show q + A.namesCharge N G + A.allCharges A ∅ N G Θ +
      (fresh k y).length + (fresh h x).length = q + (A.initialTotal N G Θ h +
      A.allCharges A ∅ N G Θ) by unfold initialTotal; change _ = q +
      ((fresh h x).length + A.namesCharge N G + (fresh k y).length +
        A.allCharges A ∅ N G Θ); omega).le.trans (Nat.add_le_add_left hc q)

end
end SFM.PriceTransport.Model
