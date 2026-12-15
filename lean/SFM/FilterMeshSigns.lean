module

public import SFM.FilterMeshCell
public import SFM.FiniteMenuPrimary
public import SFM.FiniteMenuGlobal

/-!
# Public activation tests at every threshold of an occupied cell

The common reply identifies positivity of the whole cell, acceptance
of any proposed threshold and the activation exponent. Divide both
sides of every comparison by the half-tick. The resulting quantities
belong to the preinstalled menu independently of the active minor.
-/

@[expose] public section
namespace SFM.FilterMesh
open Finset Folds Widths BaseField BaseField.Windows Kernels FiniteMenu
open scoped Classical
noncomputable section

variable {d N : ℕ} {v : Direction N d} {j : ℤ} {ι Q : Type}
    [Fintype ι] [DecidableEq ι] (q φ : ι → ℝ)

def fee (v : Direction N d) (j : ℤ) (f : Finset ι → ℝ) :=
  sweep (points d) (lo (width v) j) (hi (width v) j) (profile f q φ)

def cost (v : Direction N d) (y : ℝ) (f : Finset ι → ℝ) :=
  2 * width v * profile f q φ y

structure Same (v : Direction N d) (j : ℤ) (f g : Finset ι → ℝ) : Prop where
  positive : 0 < fee q φ v j f ↔ 0 < fee q φ v j g
  accept : ∀ y, fee q φ v j f ≤ cost q φ v y f ↔ fee q φ v j g ≤ cost q φ v y g
  depth : ∀ y, roundIndex (d+3) (fee q φ v j f) (cost q φ v y f) =
    roundIndex (d+3) (fee q φ v j g) (cost q φ v y g)

namespace Cell
variable (C : Cell v j) [Fintype Q] (proj : Finset ι → Q)
include C

theorem fee_eval (x : Q → ℝ) (off : ℝ) :
    (Repair.meshTotal q φ proj (lo (width v) j) (step d) (count v)).eval x =
      fee q φ v j (fun S => x (proj S) - off) / step d := by
  rw [eq_div_iff (step_pos d).ne',mul_comm,Repair.meshTotal_eval _ _ _ C.slice _ off,
    tick_hi,fee]

theorem cost_eval (x : Q → ℝ) (off y : ℝ) :
    (Trial.doubled q φ proj (count v) y).eval x =
      cost q φ v y (fun S => x (proj S) - off) / step d := by
  rw [Trial.doubled_eval _ _ _ C.slice _ off,tick_hi,difference,cost]

theorem same [DecidableEq Q] {F : Finset (Form Q)} {L : List Q} {x z : Q → ℝ}
    {B : ℕ} (hb : count v ≤ B) (hg : Trial.primaryMenu Q B (d+3) ⊆ F)
    (hp : Repair.primary q φ proj ⊆ L.toFinset) (he : observe F x L = observe F z L)
    (a b : ℝ) :
    Same q φ v j (fun S => x (proj S) - a) (fun S => z (proj S) - b) := by
  have h₁ := Trial.integral_mem q φ proj hb (lo (width v) j) (step d)
  have h₂ := Trial.doubled_mem q φ proj hb
  have s₁ := Repair.meshTotal_paid q φ proj (lo (width v) j) (step d) (count v) hp
  have s₂ (y) : (Trial.doubled q φ proj (count v) y).Supported L :=
    Repair.primary_supported q φ proj hp y _
  have hδ := step_pos d
  constructor
  · have h := not_congr (sign_congr (hg (subset_expand _ _ _ h₁)) s₁ he).2
    rw [C.fee_eval q φ proj x a,C.fee_eval q φ proj z b,
      not_le,not_le,div_pos_iff_of_pos_right hδ,div_pos_iff_of_pos_right hδ] at h
    exact h
  · intro y
    have h := Trial.accept_congr hg h₁ (h₂ y) s₁ (s₂ y) he
    rw [C.fee_eval q φ proj x a,C.fee_eval q φ proj z b,C.cost_eval q φ proj x a,
      C.cost_eval q φ proj z b,div_le_div_iff_of_pos_right hδ,div_le_div_iff_of_pos_right hδ] at h
    exact h
  · intro y
    apply roundIndex_congr
    intro i hi
    have h := Trial.threshold_congr hg h₁ (h₂ y) s₁ (s₂ y) he i hi
    rw [C.fee_eval q φ proj x a,C.fee_eval q φ proj z b,C.cost_eval q φ proj x a,
      C.cost_eval q φ proj z b,← mul_div_assoc,← mul_div_assoc,
      div_le_div_iff_of_pos_right hδ,div_le_div_iff_of_pos_right hδ] at h
    exact h

end Cell

end
end SFM.FilterMesh
