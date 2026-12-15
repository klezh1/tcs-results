module

public import SFM.RepairModelCost
public import SFM.PriceTransportLevel

/-!
# Measured histories for all prepared trial phases

One physical batch supports every announced phase on the list. The
cost below adds a per-bin allowance for every required calibration,
whether or not it shares addresses with a preceding one.
-/

@[expose] public section
namespace SFM.PriceTransport.Model

open Finset MeasuredSample Repair Repair.Phases Repair.Phases.Scores
open scoped Classical
noncomputable section

variable {α β γ ι κ Z : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ] [Fintype Z]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [DecidableEq κ] [LinearOrder γ]
    {A : Model α β γ ι Z} {B : Model α β γ κ Z}
    {n N D C G : ℕ} {h : History β} {U : Finset α} {θ : ℝ} {Θ : Finset ℝ}

theorem simultaneous_ready (hr : ∀ t ∈ Θ, 0 ≤ t ∧ t ≤ 1)
    (hp : A.phaseBooks N Θ ⊆ h.toFinset) :
    ∀ t ∈ Θ, ∀ n ≤ N, A.Ready n t h := by
  intro t ht n hn
  obtain ⟨hc,hb⟩ := phase_ready (A := A) (hr t ht).1 (hr t ht).2 hn (biUnion_paid hp ht)
  exact ⟨hc,hb⟩

theorem initial_lookup (hp : A.initialBook N ⊆ h.toFinset) (Θ : Finset ℝ) :
    (fresh h (A.phaseBooks N Θ)).length ≤ Θ.card * ((N+1) * (2 * readerBudget Z)) := by
  refine (fresh_biUnion _ _ _).trans ?_
  suffices hh : ∀ t ∈ Θ, (fresh h (A.phaseBook N t)).length ≤ (N+1) * (2 * readerBudget Z) by
    simpa only [nsmul_eq_mul,Nat.cast_id] using sum_le_card_nsmul Θ _ _ hh
  intro t _
  refine (fresh_biUnion _ _ _).trans ?_
  simpa only [card_range,nsmul_eq_mul,Nat.cast_id] using
    sum_le_card_nsmul (range (N+1)) (fun n => (fresh h (A.required n t)).length)
      _ (fun n hn => initial_look n A t (biUnion_paid hp hn))

def phaseCharge (B : Model α β γ κ Z) (A : Model α β γ ι Z)
    (U : Finset α) (N G : ℕ) (θ : ℝ) :=
  ∑ n ∈ range (N+1), (B.traces A U n θ).card * G

def allCharges (B : Model α β γ κ Z) (A : Model α β γ ι Z)
    (U : Finset α) (N G : ℕ) (Θ : Finset ℝ) := ∑ θ ∈ Θ, B.phaseCharge A U N G θ

def perPhase (α Z : Type) [Fintype α] [Fintype Z] (N m D C G : ℕ) :=
  (N+1) * (motionCount m D C * rate α Z G)

theorem Changes.phase (hm : B.Changes A U D) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    (hc : A.step * (2^N : ℕ) ≤ 4 * C) (hp : B.initialBook N ⊆ h.toFinset) (G : ℕ) :
    (fresh h (A.phaseBook N θ)).length + B.phaseCharge A U N G θ ≤
      perPhase α Z N U.card D C G := by
  have he (n : ℕ) (hn : n ∈ range (N+1)) : A.step * (2^n : ℕ) ≤ 4 * C :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ (mem_range.mp hn))))
      A.pos.le).trans hc
  refine (Nat.add_le_add_right (fresh_biUnion _ _ _) _).trans ?_
  rw [phaseCharge, ← sum_add_distrib]
  simpa only [perPhase,card_range,nsmul_eq_mul,Nat.cast_id] using
    sum_le_card_nsmul (range (N+1))
      (fun n => (fresh h (A.required n θ)).length + (B.traces A U n θ).card * G) _
      (fun n hn => hm.level hl hu (he n hn) (biUnion_paid hp hn) G)

theorem Changes.all (hm : B.Changes A U D) (hr : ∀ t ∈ Θ, 0 ≤ t ∧ t ≤ 1)
    (hc : A.step * (2^N : ℕ) ≤ 4 * C) (hp : B.initialBook N ⊆ h.toFinset) (G : ℕ) :
    (fresh h (A.phaseBooks N Θ)).length + B.allCharges A U N G Θ ≤
      Θ.card * perPhase α Z N U.card D C G := by
  refine (Nat.add_le_add_right (fresh_biUnion _ _ _) _).trans ?_
  rw [allCharges, ← sum_add_distrib]
  simpa only [nsmul_eq_mul,Nat.cast_id] using
    sum_le_card_nsmul Θ
      (fun t => (fresh h (A.phaseBook N t)).length + B.phaseCharge A U N G t) _
      (fun t ht => hm.phase (hr t ht).1 (hr t ht).2 hc hp G)

variable {Y : Type} {decoder : Decoder β Y} {goal : Goal β Y} {q b : ℕ}

theorem timed_post (l : List (Finset β)) (hv : Timed (post l h) q b decoder goal) :
    Timed h (q + l.length) b decoder goal := by
  induction l generalizing h with
  | nil => exact hv
  | cons a l ih => exact Timed.ask a (ih hv)

theorem timed_batch (R : Finset (Finset β))
    (hv : Timed (extend h R) q b decoder goal) :
    Timed h (q + (fresh h R).length) b decoder goal :=
  timed_post (fresh h R) hv

theorem Changes.timed (hm : B.Changes A U D) (hr : ∀ t ∈ Θ, 0 ≤ t ∧ t ≤ 1)
    (hc : A.step * (2^N : ℕ) ≤ 4 * C) (hp : B.initialBook N ⊆ h.toFinset)
    (hv : ∀ l : History β, h ⊆ l → (∀ t ∈ Θ, ∀ n ≤ N, A.Ready n t l) →
      Timed l (q + B.allCharges A U N G Θ) b decoder goal) :
    Timed h (q + Θ.card * perPhase α Z N U.card D C G) b decoder goal := by
  let r := A.phaseBooks N Θ
  have hsub : h ⊆ extend h r := fun _ hh => mem_extend.mpr (Or.inr hh)
  have hrs := simultaneous_ready (A := A) hr (extend_contains h r)
  refine (timed_batch r (hv _ hsub hrs)).mono ?_ le_rfl
  rw [Nat.add_assoc, Nat.add_comm (B.allCharges A U N G Θ)]
  exact Nat.add_le_add_left (hm.all hr hc hp G) _

end
end SFM.PriceTransport.Model
