module

public import SFM.MeasuredSampleVisitStandard

/-!
# A common bound on the number of activation phases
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


local notation "V" => standard B A U j d D C₀ L₀ hg


theorem standard_support (h : Large s n) (hm : m ≤ n)
    (hz : Fintype.card Z ≤ overhead n ^ 32) (hd : Dyadic.Good s d) :
    (V).μ.support.card ≤ n^40 := by
  have h1 : 1 ≤ n := by have := h.hn; omega
  have h2 : 2 ≤ n := h.two
  have h3 : 3 ≤ n := by have := h.hn; omega
  have hu : s.p 1 ≤ (n : ℝ) :=
    (s.mono (by decide : (1:ℤ) ≤ 32000000)).trans_eq (s.unit.trans h.actual)
  have ho : overhead n ≤ n := by exact_mod_cast h.unit_cost.trans hu
  have ho' : overhead n ^ 32 ≤ n := by exact_mod_cast (h.cost 32 (by decide)).trans hu
  have hs : Fintype.card (Signs Z) ≤ n^2 := by
    simp only [Signs,Fintype.card_option,Fintype.card_prod,Fintype.card_bool]
    exact (show _ ≤ 3*n by omega).trans ((Nat.mul_le_mul_right n h3).trans_eq (sq n).symm)
  have hpow : 2 ≤ n^7 := h2.trans (le_self_pow₀ h1 (by decide))
  calc
    _ ≤ _ := standard_phases B A U j d D C₀ L₀ hg
    _ ≤ n * (n^2*n) * (n*n^2) + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul
        ((h.dyadic_depth hd).trans ho) (Nat.mul_le_mul hs (birth_size A hm)))
        (Nat.mul_le_mul h2 (h.dyadic hd))) _
    _ = n^7+2 := by ring
    _ ≤ n^8 := by
      rw [pow_succ]
      exact (Nat.add_le_add_left hpow _).trans ((mul_two _).ge.trans (Nat.mul_le_mul_left _ h2))
    _ ≤ _ := Nat.pow_le_pow_right h1 (by decide)


end
end SFM.PriceTransport.Model.Visit
