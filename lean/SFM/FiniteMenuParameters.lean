module

public import SFM.FiniteMenuPilot
public import SFM.MeasuredSampleAbsolute
public import SFM.FiniteMenuPaid

/-!
# Size-only pilot parameters

Use a single integer logarithm across every physical and quotient call.
A public trial word and a failed absolute calibration each have probability
at most n^(-300). The reserve below allows up to n^50 such opportunities
of each kind, including adaptively selected ones with the conditional bound.
-/

@[expose] public section
namespace SFM.FiniteMenu.Parameters
open Finset Kernels MeasuredSample
open scoped Classical
noncomputable section

def layers (n : ℕ) := Nat.clog 2 (2*n)
def repeats (n : ℕ) := 300 * layers n
def bands (n : ℕ) := 305 * layers n
def calls (n : ℕ) := pilotCost (layers n) 16 (repeats n) (bands n)
def error (n : ℕ) : ℝ := 1 / (n : ℝ)^300
def reserve (n : ℕ) : ℝ := 1 / (n : ℝ)^200

variable {n : ℕ}

theorem cover (hn : 0 < n) : n < 2 ^ layers n :=
  (show n < 2*n by omega).trans_le (Nat.le_pow_clog (by decide) _)

theorem layers_pos (hn : 0 < n) : 0 < layers n :=
  Nat.clog_pos (by decide) (by omega)

theorem layers_le (n : ℕ) : layers n ≤ n+1 :=
  Nat.clog_le_of_le_pow (by rw [pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
                            exact Nat.lt_two_pow_self.le)

theorem repeat_fit (n : ℕ) : (layers n : ℝ) * 300 ≤ repeats n := by
  rw [repeats,Nat.cast_mul,Nat.cast_ofNat,mul_comm]

theorem band_fit (n : ℕ) : (layers n : ℝ) * (300+1) ≤ bands n := by
  rw [bands,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [Nat.cast_nonneg (α := ℝ) (layers n)]

theorem error_rpow (n : ℕ) : (n : ℝ) ^ (-(300:ℝ)) = error n := by
  rw [Real.rpow_neg (Nat.cast_nonneg _), error, one_div]
  congr 1
  norm_num

theorem error_nn (n : ℕ) : 0 ≤ error n := by unfold error; positivity

theorem tail (hn : 0 < n) : (1 / 2 : ℝ) ^ repeats n ≤ error n := by
  rw [div_pow, one_pow, error]
  apply one_div_le_one_div_of_le (by positivity)
  rw [repeats, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast (cover hn).le) _

theorem batch_error (hn : 2 ≤ n) :
    2 * (n : ℝ)^50 * error n ≤ reserve n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) h2
  unfold error reserve
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    mul_assoc, ← pow_add]
  calc
    _ ≤ (n : ℝ) * n ^ (50+200) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (n : ℝ) ^ (50+200+1) := (pow_succ' _ _).symm
    _ ≤ (n : ℝ) ^ 300 := pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 2).trans h2) (by decide)

theorem polylog_calls (hn : 0 < n) : calls n ≤ 2000000 * layers n ^ 3 := by
  have hp : 1 ≤ layers n := layers_pos hn
  have hl : layers n ≤ layers n ^ 3 := by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 3)
  have h2 : layers n ^ 2 ≤ layers n ^ 3 := pow_le_pow_right₀ hp (by decide)
  unfold calls pilotCost repeats bands
  nlinarith only [hp,hl,h2]

theorem calls_le (hn : 4 ≤ n) : calls n ≤ n^15 := by
  have h : 1 ≤ n := by omega
  have hl : layers n ≤ 2*n := (layers_le n).trans (by omega)
  calc
    _ ≤ 2000000 * (2*n)^3 :=
      (polylog_calls h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 3))
    _ = 16000000*n^3 := by ring
    _ ≤ n^12*n^3 := Nat.mul_le_mul_right _ ((by decide : 16000000 ≤ 4^12).trans
      (Nat.pow_le_pow_left hn _))
    _ = n^15 := (pow_add _ 12 3).symm

/-- This is the common public-letter capacity for a bounded trial product.
Its cardinality is unrelated to the number of actions in a probe. -/
def alphabet (bound n : ℕ) := (4 * bound * bound) ^ repeats n

theorem alphabet_pos {b : ℕ} (hb : 0 < b) (n : ℕ) : 0 < alphabet b n := by
  unfold alphabet
  positivity

theorem sparse_letters {a b c : ℕ} (ha : a ≤ b) (hc : c ≤ b) :
    (4 * a * c) ^ repeats n ≤ alphabet b n :=
  Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left 4 ha) hc) _

theorem primary_letters {a b c : ℕ} (ha : a ≤ b) (hc : c ≤ b) :
    (a * c) ^ repeats n ≤ alphabet b n :=
  Nat.pow_le_pow_left (Nat.mul_le_mul (ha.trans (by omega : b ≤ 4*b)) hc) _

end
end SFM.FiniteMenu.Parameters
