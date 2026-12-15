module
public import SFM.InformationCostGuardMachine

/-!
# Decoding the state before the terminal check

Every positive prefix gives a genuine execution of the nominal
policy. The same public terminal frame recovers its payload and
its paid history, even if multiple rows remain possible.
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

structure Complete : Prop where
  positive : (v₀).1.positive
  paid : (v₀).1.paid = (v₀).2
  last : (v₀).1.data.1 = 0
  passes : (M₀).passes a₀ h l
  trace : ∃ z, Follows T₀ (x i) p z ∧ (v₀).2 = addresses h z.log ∧
    payload (v₀).1.data = some z.answer

variable [Fintype R]

theorem decoded (hw : ∀ j, 0 ≤ w j) (hi : 0 < w i) (hl : l.length = q+a)
    (hL : 0 < (M₀).likelihood P x a₀ h i l) :
    Complete B y ok P x p w i l := by
  have he : (v₀).1.paid = (v₀).2 ∧ ∀ j, (v₀).1.weight j =
      w j * (M₀).likelihood P x a₀ h j l := (F₀).finish_state P x a₀ l
  have hn (j : ι) : 0 ≤ (v₀).1.weight j := by
    rw [he.2]
    exact mul_nonneg (hw _) ((M₀).likelihood_nonneg _ _ _ _ _ _)
  have hp : (v₀).1.positive := by
    refine ⟨hn,sum_pos' (fun j _ => hn j) ⟨i,mem_univ _,?_⟩⟩
    rw [he.2]
    exact mul_pos hi hL
  have hf := RelativeGain.Physical.support P x p w (q+a)
    (executes B y ok) (fun _ _ => True) (steps_le p) hw hi (Run.encode _ l)
    (by rw [Run.encode_list l hl]; exact hL)
  dsimp only at hf
  rw [Run.encode_list l hl] at hf
  obtain ⟨u,_,_,hs,hpaid,_,hpass⟩ := hf
  let z := execute T₀ (x i) p u
  refine ⟨hp,he.1,?_,hpass,z,follows T₀ (x i) p u,hpaid,?_⟩
  · exact congrArg Prod.fst hs
  · exact congrArg payload hs

end
end SFM.InformationCost.Guarded
