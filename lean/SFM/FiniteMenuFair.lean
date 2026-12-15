module

public import SFM.FiniteMenuGlobal

/-!
# Uniform finite choices under the common menu

All operations below cost zero table calls. A tuple of k independent
signs uses k binary signals. Uniform selection from a list draws a
position, so repeated entries receive their correct multiplicity.
-/

@[expose] public section
namespace SFM.FiniteMenu
open Finset Kernels Simulation Catalogue
open scoped Classical
noncomputable section

namespace Fair
variable {Q Y A : Type} {F : Finset (Form Q)} {h : List Q}

def two (Q : Type) : Form Q := (const 1).combine (const 1) 1 1

variable (h₁ : const 1 ∈ F) (h₂ : two Q ∈ F)

def toss : (menu F).Label h :=
  coin h₁ h₂ (const_supported 1)
    (Form.combine_supported (const_supported 1) (const_supported 1) _ _)

theorem prob [Fintype Q] (x : Q → ℝ) :
    ((menu F).ratio (toss (h := h) h₁ h₂).val).prob x = 1 / 2 := by
  norm_num [toss, menu, coin, Ratio.prob, two, Form.eval_combine]

def tape : (k : ℕ) → Policy Q (Menu.Signs ↥F) (Fin k → Bool) (menu F).Label h 0 k
  | 0 => .output (fun _ => false)
  | k+1 => .signal (toss h₁ h₂) fun b =>
    InternalPrice.report (Fin.cons b) (tape k)

theorem tape_payoff [Fintype Q] (x : Q → ℝ) (k : ℕ) (g : (Fin k → Bool) → ℝ) :
    payoff (menu F) x g (tape (h := h) h₁ h₂ k) = (∑ i, g i) / 2 ^ k := by
  induction k with
  | zero =>
    rw [tape, payoff, Fintype.sum_unique, pow_zero, div_one]
    exact congrArg g (Subsingleton.elim _ _)
  | succ k ih =>
    rw [tape, payoff, prob]
    let e : Bool × (Fin k → Bool) ≃ (Fin (k+1) → Bool) :=
      Fin.consEquiv (fun _ => Bool)
    rw [← e.sum_comp g, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [mix, InternalPrice.payoff_report, ih, Function.comp_apply, pow_succ]
    change (1:ℝ) / 2 * ((∑ i, g (Fin.cons true i)) / 2 ^ k) +
      (1 - 1 / 2) * ((∑ i, g (Fin.cons false i)) / 2 ^ k) =
      ((∑ i, g (Fin.cons true i)) + ∑ i, g (Fin.cons false i)) / (2 ^ k * 2)
    ring

variable [Fintype A]

def choose (fallback : Y) (u : A → Y)
    (hf : masses (fun _ : A => const 1) ⊆ F) :
    Policy Q (Menu.Signs ↥F) Y (menu F).Label h 0 (Fintype.card A) :=
  InternalPrice.report (fun i => Option.elim i fallback u)
    (sample _ F hf (fun _ => const_supported 1))

theorem choose_payoff [Fintype Q] (fallback : Y) (u : A → Y)
    (hf : masses (fun _ : A => const 1) ⊆ F) (x : Q → ℝ) (g : Y → ℝ) :
    payoff (menu F) x g (choose (h := h) fallback u hf) =
      if 0 < Fintype.card A then (∑ i, g (u i)) / (Fintype.card A : ℝ)
      else g fallback := by
  rw [choose, InternalPrice.payoff_report, sample_payoff _ _ _ _ _ (fun _ => by simp)]
  simp

def fromList (fallback : Y) (L : List Y)
    (hf : masses (fun _ : Fin L.length => const 1) ⊆ F) :
    Policy Q (Menu.Signs ↥F) Y (menu F).Label h 0 L.length :=
  MeasuredSample.widen (choose fallback L.get hf) le_rfl (Fintype.card_fin _).le

theorem fromList_payoff [Fintype Q] (fallback : Y) (L : List Y)
    (hf : masses (fun _ : Fin L.length => const 1) ⊆ F) (x : Q → ℝ) (g : Y → ℝ) :
    payoff (menu F) x g (fromList (h := h) fallback L hf) =
      if 0 < L.length then (∑ i, g (L.get i)) / (L.length : ℝ) else g fallback := by
  rw [fromList, MeasuredSample.payoff_widen, choose_payoff, Fintype.card_fin]

end Fair

namespace Global
variable {n : ℕ} (P : Global n) {h : List (Addr n)}

theorem fair_one : const 1 ∈ P.target := P.measured_in (P.constant P.one)

theorem fair_two : Fair.two (Addr n) ∈ P.target := P.double (P.constant P.one)

theorem fair_list {Y : Type} {L : List Y} (hL : L.length ≤ P.bound) :
    masses (fun _ : Fin L.length => const 1) ⊆ P.target :=
  P.amounts (fun _ => P.constant P.one) (by simpa using hL)

end Global
end
end SFM.FiniteMenu
