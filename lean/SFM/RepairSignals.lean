module

public import SFM.RepairReceipt

/-!
# Signal length of one signed price draw

We charge every individual coin in the measured binary protocol.
The logarithmic factors in the charge are absorbed by the padded
dimension before counting the repetitions.
-/

@[expose] public section
namespace SFM.Repair.Limits

open Finset InformationCost PriceTransport MeasuredSample MeasuredSample.Mesh.Bin
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {n d k J L : ℕ} {α ι Z : Type} [Fintype α] [Fintype ι] [Fintype Z]

theorem overhead_pow (h : Large s n) (d : ℕ) (hd : d ≤ 8192) : overhead n ^ d ≤ n := by
  have he := (h.cost d hd).trans
    ((s.mono (show (1:ℤ) ≤ 32000000 by decide)).trans_eq (s.unit.trans h.actual))
  exact_mod_cast he

theorem overhead_le (h : Large s n) : overhead n ≤ n := by
  simpa only [pow_one] using overhead_pow h 1 (by decide)

private theorem draw_bits (hn : 32 ≤ n) (hl : L ≤ n) (hj : J ≤ n) :
    drawBits (2*n) L J ≤ 100 * n^3 := by
  have he : drawBits (2*n) L J ≤ drawBits (2*n) n n := by
    unfold drawBits; dsimp only; gcongr
  refine he.trans ?_
  have h₁ : n ≤ n*n := Nat.le_mul_of_pos_left _ (by omega)
  have h₂ : n*n ≤ n*n*n := Nat.le_mul_of_pos_right _ (by omega)
  unfold drawBits
  dsimp only
  ring_nf at h₁ h₂ ⊢
  omega

theorem bits (h : Large s n) (ha : Fintype.card α ≤ n+1)
    (hi : Fintype.card ι ≤ n+1) (hz : Fintype.card Z ≤ overhead n ^ 32)
    (hl : L ≤ overhead n) (hj : J ≤ overhead n) (hd : d+1 ≤ overhead n) :
    Model.bits α ι Z (2*n) L J + (d+1) ≤ n^10 := by
  have hn := h.hn
  have h₀ := overhead_le h
  have h₁ : n ≤ n^3 := by
    rw [show 3 = 1+2 by decide,pow_add,pow_one]
    exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have h₂ : 200 * n^3 ≤ n^10 := by
    rw [show 10 = 7+3 by decide,pow_add]
    exact Nat.mul_le_mul_right _ ((show 200 ≤ (32:ℕ)^7 by decide).trans
      (Nat.pow_le_pow_left hn _))
  have h₃ : Rows.cardinal Z ≤ n := (groups_le hz).trans (overhead_pow h 64 (by decide))
  have h₄ : MeasuredSample.Mesh.depth α ≤ n :=
    (Nat.le_succ _).trans ((h.levels (by omega)).trans h₀)
  have h₅ := draw_bits hn (hl.trans h₀) (hj.trans h₀)
  unfold Model.bits maxBits MeasuredSample.Mesh.correctionBits
  omega

theorem price_bits (h : Large s n) (ha : Fintype.card α ≤ n+1)
    (hi : Fintype.card ι ≤ n+1) (hz : Fintype.card Z ≤ overhead n ^ 32)
    (hd : Dyadic.Good s d) :
    Model.bits α ι Z (2*n) (Sparse.levels (2*n)) (305 * Sparse.levels (2*n)) +
      (d+1) ≤ n^10 :=
  bits h ha hi hz (parameters n).1 (parameters n).2.2 (h.dyadic_depth hd)

end
end SFM.Repair.Limits
