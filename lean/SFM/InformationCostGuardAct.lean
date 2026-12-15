module
public import SFM.InformationCostGuardPrefix

/-!
# The only possible check letter

At an executed terminal frame the check adds no charge. It leaves
the answer and the exact address list intact. The only change to
the posterior is to keep the rows consistent with that letter.
-/

@[expose] public section
namespace SFM.InformationCost.Guarded
open Finset Kernels Prior PolicyTrace MeasuredSample MeasuredSample.Run
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y Z ι D : Type} {S : List Q → Type}
    [Fintype ι] (B : Type) [Fintype B] (y : Y) (ok : ι → Z → Prop)
    (P : Problem Ω Code Q A R Y S) (x : ι → Ω)
    {h : List Q} {q a : ℕ} (p : Policy Q R Z S h q a) (w : ι → ℝ)

local notation "F₀" => (control B y ok Q R S)
local notation "M₀" => (motor B y ok P x)
local notation "a₀" => (start p w)
local notation "T₀" => (withAnswer P (fun _ (_ : Z) => True))

variable (i : ι) (l : List (Letter R B))
local notation "v₀" => (Machine.finish M₀ a₀ h l)

variable (hp : Complete B y ok P x p w i l) (e : Letter R B)
local notation "accepted" => (accepts ok (State.data (Prod.fst v₀)) i)
local notation "expected" => (Sum.inr (Sum.inl (decide accepted)) : Letter R B)
local notation "v₁" => (Machine.finish M₀ a₀ h (l ++ [e]))

include hp

theorem action_at :
    (M₀).act (v₀).1 (v₀).2 = .check (fun j => decide (accepts ok (v₀).1.data j)) := by
  rw [← hp.paid]
  unfold motor
  rw [Rule.machine_act,zero B y ok _ hp.positive hp.last]

theorem after :
    (v₁).1.data = (v₀).1.data ∧ (v₁).2 = (v₀).2 := by
  rw [Machine.finish_append,Machine.finish,Machine.finish,action_at B y ok P x p w i l hp]
  change ((F₀).step (v₀).1).next e = (v₀).1.data ∧ _
  rw [zero B y ok _ hp.positive hp.last]
  exact ⟨rfl,rfl⟩

theorem passes :
    (M₀).passes a₀ h (l ++ [e]) ↔
      (Action.check (h := (v₀).2) (B := B) (S := S)
        (fun j => decide (accepts ok (v₀).1.data j))).keep e = true := by
  rw [Machine.passes_append,Machine.passes,Machine.passes,action_at B y ok P x p w i l hp]
  exact ⟨fun hh => hh.2.1, fun hh => ⟨hp.passes,hh,trivial⟩⟩

theorem letter_prob :
    (M₀).likelihood P x a₀ h i (l ++ [e]) =
      (M₀).likelihood P x a₀ h i l * (if expected = e then 1 else 0) := by
  rw [Machine.likelihood_append,Machine.likelihood,Machine.likelihood,
    action_at B y ok P x p w i l hp]
  rcases e with z | a | r <;> simp [Action.prob]

theorem passes_iff (he : 0 < (M₀).likelihood P x a₀ h i (l ++ [e])) :
    (M₀).passes a₀ h (l ++ [e]) ↔ accepted := by
  rw [letter_prob B y ok P x p w i l hp] at he
  split at he
  · rename_i h'
    subst e
    rw [passes B y ok P x p w i l hp]
    simp [Action.keep]
  · simp at he

end
end SFM.InformationCost.Guarded
