module
public import SFM.InformationCostGuardAct

/-!
# One answer on all surviving rows

Decoding precedes application of the possibly noninjective save map.
Thus a single answer witnesses all surviving rows simultaneously.
-/

@[expose] public section
namespace SFM.InformationCost.Guarded
open Finset Kernels Prior PolicyTrace MeasuredSample MeasuredSample.Run
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y Z ι D : Type} {S : List Q → Type}
    [Fintype ι] (B : Type) [Fintype B] (y : Y) (ok : ι → Z → Prop)
    (P : Problem Ω Code Q A R Y S) (x : ι → Ω)
    {σ : Type} (u : State ι Q σ) (hu : u.positive)
    {q a : ℕ} (p : Policy Q R Z S u.paid q a) (save : Z → D)

local notation "M₀" => (motor B y ok P x)
local notation "a₀" => (start p (State.weight u))
local notation "T₀" => (withAnswer P (fun _ (_ : Z) => True))
local notation "p₀" => (plan B y ok P x p (State.weight u) save)

variable (l : List (Letter R B))
local notation "v₀" => (Machine.finish M₀ a₀ (State.paid u) l)
local notation "u₁" => (Plan.finish P x p₀ u l)

def result : Option Z := payload (v₀).1.data

theorem saved : (u₁).data = (result B y ok P x u p l).map save := by
  rw [plan,Plan.universal_finish]
  rfl

variable [Fintype R]
include hu

theorem finished (hl : l.length = q+a+1) (i : ι) (hi : 0 < (u₁).weight i) :
    ∃ z, Follows T₀ (x i) p z ∧ (u₁).paid = addresses u.paid z.log ∧
      result B y ok P x u p l = some z.answer ∧
      (p₀).calls u l ≤ q ∧ ((p₀).passes u l ↔ ok i z.answer) := by
  rw [plan,Plan.universal_finish] at hi
  simp only [plan,Plan.universal_finish,Plan.universal_calls,Plan.universal_passes,result]
  change 0 < u.weight i * (M₀).likelihood P x a₀ u.paid i l at hi
  have hwi := pos_of_mul_pos_left hi ((M₀).likelihood_nonneg _ _ _ _ _ _)
  have hL := pos_of_mul_pos_right hi (hu.1 i)
  induction l using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton l e _ =>
    have hl' : l.length = q+a := by simpa using hl
    have hL' := hL
    rw [Machine.likelihood_append] at hL'
    have hp := decoded B y ok P x p u.weight i l hu.1 hwi hl'
      (pos_of_mul_pos_left hL' ((M₀).likelihood_nonneg _ _ _ _ _ _))
    obtain ⟨z,hz,ha,hv⟩ := hp.trace
    have ht := after B y ok P x p u.weight i l hp e
    refine ⟨z,hz,ht.2.trans ha,?_,?_,?_⟩
    · exact (congrArg payload ht.1).trans hv
    · have hh := (M₀).calls_paid a₀ u.paid (l ++ [e])
      rw [ht.2,ha,addresses_length] at hh
      exact (Nat.add_left_cancel hh).symm.le.trans hz.caps.1
    · exact (passes_iff B y ok P x p u.weight i l hp e hL).trans (by simp [accepts,hv])

theorem completed (hl : l.length = q+a+1) (hv : (u₁).positive) :
    (p₀).calls u l ≤ q ∧ ∃ z : Z, (u₁).data = some (save z) ∧
      ∀ i, 0 < (u₁).weight i → ((p₀).passes u l ↔ ok i z) ∧
        ∃ r, Follows T₀ (x i) p r ∧ (u₁).paid = addresses u.paid r.log ∧ r.answer = z := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hv.2.ne'
  obtain ⟨z,_,_,hz,hc,_⟩ := finished B y ok P x u hu p save l hl i ((hv.1 i).lt_of_ne hi.symm)
  refine ⟨hc,z.answer,?_,?_⟩
  · rw [saved,hz]; rfl
  intro j hj
  obtain ⟨r,hr,ha,he,_,hp⟩ := finished B y ok P x u hu p save l hl j hj
  have h := Option.some.inj (he.symm.trans hz)
  exact ⟨h ▸ hp,r,hr,ha,h⟩

end
end SFM.InformationCost.Guarded

