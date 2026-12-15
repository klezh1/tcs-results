module

public import SFM.FiniteMenuParameters
public import SFM.MeasuredSampleBitCount

/-!
# Transcript reserve for absolute pilots

The table cost is polylogarithmic. This estimate also counts the
binary signals used to choose public subsets and bucket assignments.
An initial read, a public word and a terminal error check are included.
-/

@[expose] public section
namespace SFM.FiniteMenu.Parameters
open MeasuredSample
noncomputable section

variable {n m : ℕ}

private theorem bit_estimate {L : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n) (hm : m ≤ n) :
    pilotBits m L 16 (300*L) (305*L) ≤ 13000000 * n * L^4 := by
  have h1 : n ≤ n*L := Nat.le_mul_of_pos_right _ hL
  have h2 : n*L ≤ n*L^2 := Nat.mul_le_mul_left _ (by simpa using
    (pow_le_pow_right₀ hL (by decide : 1 ≤ 2)))
  have h3 : n*L^2 ≤ n*L^3 := Nat.mul_le_mul_left _ (pow_le_pow_right₀ hL (by decide))
  have h4 : n*L^3 ≤ n*L^4 := Nat.mul_le_mul_left _ (pow_le_pow_right₀ hL (by decide))
  have L1 : L ≤ n*L := Nat.le_mul_of_pos_left _ hn
  have L2 : L^2 ≤ n*L^2 := Nat.le_mul_of_pos_left _ hn
  have L3 : L^3 ≤ n*L^3 := Nat.le_mul_of_pos_left _ hn
  have L4 : L^4 ≤ n*L^4 := Nat.le_mul_of_pos_left _ hn
  have use_n : pilotBits m L 16 (300*L) (305*L) ≤ pilotBits n L 16 (300*L) (305*L) := by
    unfold pilotBits calibBits drawBits
    dsimp only
    gcongr
  refine use_n.trans ?_
  unfold pilotBits calibBits drawBits
  dsimp only
  rw [max_eq_left (by omega)]
  linarith only [hL,h1,h2,h3,h4,L1,L2,L3,L4]

def steps (m n : ℕ) :=
  calls n + pilotBits m (layers n) 16 (repeats n) (bands n) + 3

theorem pilot_steps (hn : 0 < n) (hm : m ≤ n) :
    steps m n ≤ 16000000 * n * layers n ^ 4 := by
  have hL := layers_pos hn
  have h : 1 ≤ layers n^3 := one_le_pow₀ hL
  have hu : layers n^3 ≤ n * layers n^4 :=
    (pow_le_pow_right₀ hL (by decide : 3 ≤ 4)).trans (Nat.le_mul_of_pos_left _ hn)
  unfold steps repeats bands
  linarith only [polylog_calls hn,bit_estimate hL hn hm,h,hu]

theorem pilot_length (hn : 32 ≤ n) (hm : m ≤ n) : steps m n ≤ n ^ 11 := by
  have hp : 0 < n := by omega
  have hL : layers n ≤ 2*n := (layers_le n).trans (by omega)
  calc
    _ ≤ 16000000 * n * (2*n)^4 := (pilot_steps hp hm).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _))
    _ = 256000000 * n^5 := by ring
    _ ≤ n^6*n^5 := Nat.mul_le_mul_right _ ((by decide : 256000000 ≤ 32^6).trans
      (Nat.pow_le_pow_left hn _))
    _ = n^11 := (pow_add _ 6 5).symm

theorem proposal_length (hn : 32 ≤ n) {a b : ℕ}
    (ha : a ≤ n^38) (hb : b ≤ n^49) (hm : m ≤ n) :
    a * steps m n + b ≤ n^50 := by
  refine (Nat.add_le_add (Nat.mul_le_mul ha (pilot_length hn hm)) hb).trans ?_
  rw [← pow_add, show 38+11=49 by decide, ← two_mul]
  exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ n)).trans_eq (pow_succ' n 49).symm

end
end SFM.FiniteMenu.Parameters
