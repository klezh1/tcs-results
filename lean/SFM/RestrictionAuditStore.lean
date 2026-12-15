module

public import SFM.RestrictionAuditEpoch

/-!
# Updating a stored hidden event without observing it

The public decision stores a new epoch description. Its observation is
constant. In particular narrowing the hidden event alters no posterior
weights and contributes no probability of a failed virtual test.
-/

@[expose] public section
namespace SFM.RestrictionAudit

open Finset Movement Prior Kernels
open scoped Classical
noncomputable section

variable {ι Q R B σ Ω A Y Code : Type} {S : List Q → Type} [Fintype B]
    (u : State ι Q σ) (v : σ) (P : Problem Ω Code Q A R Y S) (x : ι → Ω)

def store : Decision ι Q R B σ S u := ⟨.check (fun _ => true), fun _ => v⟩

local notation "D" => (store (R := R) (B := B) (S := S) u v)

theorem store_free : (D).action.calls = 0 ∧ (D).action.coins = 0 ∧
    (D).action.paid = u.paid ∧ (∀ e : Letter R B, (D).action.keep e = false →
      ∀ i, (D).action.prob P x i e = 0) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro e he i
  rcases e with r | b | t
  · rfl
  · cases b <;> simp_all [store, Action.keep, Action.prob]
  · rfl

theorem store_weight :
    (D).advance P x (.inr (.inl true)) = ⟨v, u.paid, u.weight⟩ := by
  simp [Decision.advance, store, Action.prob, Action.paid]

variable [Fintype ι]

theorem store_risk (hu : u.positive) : prob (u.rows hu).p (D).action.fault = 0 := by
  simp [prob, flag, store, Action.fault]

theorem store_only (π : Kernels.Law Ω ι) (hu : u.positive) {e : Letter R B}
    (hp : ((D).advance P π.sample e).positive) : e = .inr (.inl true) := by
  obtain ⟨_,_,_,hi⟩ := (D).parent P π e hu.1 hp
  rcases e with r | b | t
  · simp [store, Action.prob] at hi
  · cases b
    · simp [store, Action.prob] at hi
    · rfl
  · simp [store, Action.prob] at hi

namespace Epoch
variable {n : ℕ} {g : Ground n} (E : Epoch g ι) (X : ι → Finset (Fin n))
  (m : Ground.Move E.live) (save : Epoch g ι → σ)

local notation "F" => (store (R := R) (B := B) (S := S) u (save (E.next X m)))

theorem store_next (π : Kernels.Law Ω ι) (hu : u.positive) (hv : E.Valid X u.weight)
    {e : Letter R B} (hp : ((F).advance P π.sample e).positive) :
    (F).advance P π.sample e = ⟨save (E.next X m), u.paid, u.weight⟩ ∧
    (E.next X m).live.size + 1 = E.live.size ∧
    (E.next X m).Valid X ((F).advance P π.sample e).weight := by
  rw [store_only _ _ P π hu hp, store_weight]
  exact ⟨rfl, E.next_size X m, E.next_valid X m hv⟩

end Epoch

end
end SFM.RestrictionAudit
