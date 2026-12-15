module

public import SFM.EpochCountsAmount
public import SFM.SparseMaskSize

/-!
# The full sparse coefficient at one station

An entry is a field in a support slot, with its own set of parity
families. Subdividing at most the thirty-second power of the padded
logarithm leaves room for both these sums in the unit scale.
-/

@[expose] public section
namespace SFM.InformationCost.Large
open Finset Budget CenterUpdate LiveProgress LiveProgress.Reset LiveProgress.Reset.Design Repair
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (h : Large s n)
  (hm : Fintype.card V ≤ n+2) (hd : Dyadic.Good s d)
  (R : Design H k n d) (P : H.Active α) (hi : Fintype.card P.Index ≤ n)
  (he : Fintype.card (Entries V κ n) ≤ overhead n ^ 16)
  (hb : (b:ℝ) ≤ (overhead n:ℝ)^32)

include h hm hd hi hb

section
omit [Fintype σ] [DecidableEq V]

theorem group_cost : groupLimit P n d b ≤ (overhead n:ℝ)^40 := by
  have hf : BaseField.Slots.mult (MaskIndex P n d) ≤ (overhead n:ℝ)^7 := by
    rw [BaseField.Slots.mult]
    exact_mod_cast h.sparse_fields hm hi hd
  have hu : (28:ℝ) ≤ overhead n := by
    exact_mod_cast (show 28 ≤ 2^20 by decide).trans (overhead_min n)
  refine (mul_le_mul (mul_le_mul hu hf (Nat.cast_nonneg _) (by positivity))
    hb (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [← pow_succ',← pow_add]

theorem group_limit : groupLimit P n d b ≤ (n : ℝ) := by
  exact (h.group_cost hm hd P hi hb).trans ((h.cost 40 (by decide)).trans
    ((s.mono (show (1:ℤ) ≤ 32000000 by decide)).trans_eq (s.unit.trans h.actual)))

theorem sparse_unit :
    Sparse.weight n (Design.gap V n) (groupLimit P n d b) ≤ (overhead n:ℝ)^48 :=
  h.sparse_charge hm (by unfold groupLimit BaseField.Slots.mult; positivity)
    (h.group_cost hm hd P hi hb)

end

theorem sparse_row (j : Entries V κ n) :
    (∑ _ : R.Groups j, Sparse.weight n (Design.gap V n) (groupLimit P n d b))
      ≤ (overhead n:ℝ)^50 := by
  have hu : (Fintype.card (R.Groups j) : ℝ) ≤ (overhead n : ℝ)^2 := by
    exact_mod_cast Strips.group_count (G := H.G) (a := slope V d)
      (ζ := Dyadic.unit d) (d := R.sheets.depth) j
  refine (sum_le_sum (s:=univ) fun (_ : R.Groups j) _ => h.sparse_unit hm hd P hi hb).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (pow_add _ 2 48).symm

include he in
theorem sparse_total :
    (∑ j, ∑ _ : R.Groups j, Sparse.weight n (Design.gap V n) (groupLimit P n d b))
      ≤ s.p 1 := by
  have hu : (Fintype.card (Entries V κ n) : ℝ) ≤ (overhead n:ℝ)^16 := by exact_mod_cast he
  refine (sum_le_sum (s:=univ) fun j _ => h.sparse_row hm hd R P hi hb j).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
  rw [← pow_add]
  exact h.cost _ (by decide)

end
end SFM.InformationCost.Large
