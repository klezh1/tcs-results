module

public import SFM.EpochCountsScores
public import SFM.InformationCostLargeInteger

/-!
# Explicit dyadic coefficients of a scene invoice

The projected positions lie on one mesh in the unit interval. Their
integer numerators, the physical period and the square of each
subdivision count are all represented in the fixed public menu.
-/

@[expose] public section
namespace SFM.BaseField.Runs
open Repair
noncomputable section

theorem dyadic_small {ι : Type} (d : ℕ) (v : ι → ℝ) (l : List ι)
    (hm : ∀ i ∈ l, (0 ≤ v i ∧ v i ≤ 1) ∧ aligned 0 (Dyadic.unit d) (v i)) :
    Small d (2^d) (fun i => v i - 0) l := by
  intro i hi
  obtain ⟨⟨hl,hu⟩,z,hz⟩ := hm i hi
  rw [zero_add,Dyadic.unit,mul_one_div] at hz
  have hp : 0 < (Dyadic.size d:ℝ) := Nat.cast_pos.mpr (Dyadic.size_pos _)
  have ha : |v i| ≤ 1 := (abs_of_nonneg hl).trans_le hu
  rw [hz,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul] at ha
  refine ⟨z,?_,?_⟩
  · exact_mod_cast ha
  · simpa only [sub_zero,Dyadic.size,Nat.cast_pow,Nat.cast_ofNat] using hz

end
end SFM.BaseField.Runs

namespace SFM.FiniteMenu.Global.Sized
open Repair InformationCost
noncomputable section

variable {n d : ℕ} {G : Global n} (hs : G.Sized)

include hs in
theorem divisor {A : ℕ} (hn : 0 < n) (hA : A ≤ n) : Listed G.numbers ((A:ℝ)^2) := by
  have ha := (Nat.pow_le_pow_left hA 2).trans (hs.finite_power (by decide) hn)
  refine ⟨_,G.fraction ha (show 1 ≤ G.bound from Nat.succ_pos _),?_⟩
  simp

include hs in
theorem period {s : Budget.Scale} (H : Large s n) (hd : Dyadic.Good s d)
    {r : ℝ} {k : ℕ} (hp : r = 4 * (k:ℝ) * Dyadic.unit d) (hr : r ≤ 8) :
    Listed G.numbers (2*r) := by
  rw [Dyadic.unit,mul_one_div] at hp
  have ht : 0 < (Dyadic.size d:ℝ) := Nat.cast_pos.mpr (Dyadic.size_pos _)
  have hu : 8*k ≤ 16 * Dyadic.size d := by
    have he := (div_le_iff₀ ht).mp (hp.symm.trans_le hr)
    exact_mod_cast (show (8:ℝ)*k ≤ 16 * Dyadic.size d by linarith only [he])
  have hb : Dyadic.size d ≤ n^2 := H.dyadic hd
  have hv : 8*k ≤ G.bound := by
    refine hu.trans ((Nat.mul_le_mul ((Nat.pow_le_pow_left H.two 4) :
      16 ≤ n^4) hb).trans ?_)
    rw [← pow_add]
    exact hs.finite_power (by decide) (by have := H.two; omega)
  refine ⟨_,G.fraction hv (hb.trans (hs.finite_power (by decide) (by have := H.two; omega))),?_⟩
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,Nat.cast_mul,Nat.cast_ofNat,hp]
  ring

end
end SFM.FiniteMenu.Global.Sized
