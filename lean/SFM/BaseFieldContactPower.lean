module

public import SFM.BaseFieldPairScale
import Mathlib.Tactic.Positivity

/-!
# A finite dyadic witness for each nonempty pair of sides

Take the largest dyadic threshold met by every cross distance. Some
pair must lie within twice that threshold, including the unit endpoint.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Finset
open scoped Classical
noncomputable section

abbrev ContactIndex (n : ℕ) := Fin (Nat.clog 2 (n^2)+1)

def contactScale {n : ℕ} (j : ContactIndex n) := (1/2 : ℝ)^j.val

variable {s : Budget.Scale} {n : ℕ}

theorem contactScale_le (j : ContactIndex n) : contactScale j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem last_contact (hs : s.n = (n : ℝ)) :
    (1/2 : ℝ) ^ Nat.clog 2 (n^2) ≤ s.p (-32000064) := by
  have hn : s.p 64000000 = (n:ℝ)^2 := by rw [← hs,sq,← s.unit,s.mul]; rfl
  have hu : (n:ℝ)^2 ≤ (2:ℝ) ^ Nat.clog 2 (n^2) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n^2)
  refine le_trans ?_ (s.mono (show (-64000000:ℤ) ≤ -32000064 by decide))
  rw [one_div_pow,div_le_iff₀ (by positivity)]
  have hm := mul_le_mul_of_nonneg_left (hn.le.trans hu) (s.nn (-64000000))
  rw [s.mul,show (-64000000:ℤ) + 64000000 = 0 by decide,s.pzero] at hm
  exact hm

theorem contact_power {ι : Type} (hs : s.n = (n:ℝ)) {L R : Finset ι}
    (hl : L.Nonempty) (hr : R.Nonempty) (d : ι → ι → ℝ)
    (hb : ∀ i ∈ L, ∀ j ∈ R, s.p (-32000064) ≤ d i j ∧ d i j ≤ 1) :
    ∃ k : ContactIndex n,
      s.p (-32000065) ≤ contactScale k ∧
      (∀ i ∈ L, ∀ j ∈ R, contactScale k ≤ d i j) ∧
      ∃ i ∈ L, ∃ j ∈ R, d i j ≤ 2 * contactScale k := by
  let good (k : ℕ) := ∀ i ∈ L, ∀ j ∈ R, (1/2 : ℝ)^k ≤ d i j
  have hlast : good (Nat.clog 2 (n^2)) :=
    fun i hi j hj => (last_contact hs).trans (hb i hi j hj).1
  have hex : ∃ k, good k := ⟨_,hlast⟩
  let k : ContactIndex n := ⟨Nat.find hex,Nat.lt_succ_of_le (Nat.find_min' hex hlast)⟩
  have close : ∃ i ∈ L, ∃ j ∈ R, d i j ≤ 2 * contactScale k := by
    unfold contactScale
    change ∃ i ∈ L, ∃ j ∈ R, d i j ≤ 2 * (1/2:ℝ) ^ Nat.find hex
    cases e : Nat.find hex with
    | zero =>
      obtain ⟨i,hi⟩ := hl
      obtain ⟨j,hj⟩ := hr
      exact ⟨i,hi,j,hj,(hb i hi j hj).2.trans (by norm_num)⟩
    | succ v =>
      have hn := Nat.find_min hex (show v < Nat.find hex by omega)
      unfold good at hn
      push Not at hn
      obtain ⟨i,hi,j,hj,hd⟩ := hn
      refine ⟨i,hi,j,hj,hd.le.trans_eq ?_⟩
      rw [pow_succ]
      ring
  refine ⟨k,?_,Nat.find_spec hex,close⟩
  obtain ⟨i,hi,j,hj,hd⟩ := close
  linarith only [hd,(hb i hi j hj).1,s.nn (-32000065),
    s.step_le (show (-32000065:ℤ) < -32000064 by decide)]

end
end SFM.LiveProgress.Reset

