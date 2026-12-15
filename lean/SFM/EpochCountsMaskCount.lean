module

public import SFM.EpochCountsMask

/-!
# The cumulative number of occupied positions on all requested rows

This estimate retains a single polylogarithmic multiplier, even after
summing over all advertised parity and phase pairs.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity BaseField InformationCost InternalPrice
open FiniteMenu FiniteMenu.Parameters FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)

theorem ballot_poly (he : Fintype.card (Entries V κ n) ≤ overhead n ^ 16) :
    Fintype.card R.Ballot ≤ overhead n ^ 20 := by
  have hr := Nat.le_of_succ_le (InformationCost.Large.repeat_count n)
  rw [Fintype.card_sigma]
  refine (sum_le_sum (s:=univ) fun j _ =>
    show Fintype.card (R.Groups j × Fin (repeats n) × Fin (repeats n)) ≤
      overhead n ^ 4 from ?_).trans ?_
  · have hh : Fintype.card (Fin (repeats n) × Fin (repeats n)) ≤ overhead n * overhead n := by
      rw [Fintype.card_prod,Fintype.card_fin]
      exact Nat.mul_le_mul hr hr
    rw [Fintype.card_prod]
    apply (Nat.mul_le_mul (Strips.group_count (G:=H.G) (a:=slope V d)
      (ζ:=Repair.Dyadic.unit d) (d:=R.sheets.depth) j) hh).trans
    rw [← sq,← pow_add]
  · rw [sum_const,card_univ,smul_eq_mul]
    apply (Nat.mul_le_mul_right _ he).trans
    rw [← pow_add]

variable (fresh : R.FreshRows)
    (he : Fintype.card (Entries V κ n) ≤ overhead n^16)
    {C : ℝ} (hn : 0 ≤ C) (ht : R.Loads P fresh C)

include he hn ht in
theorem sum_rows (A : R.Ballot → Rows (n^2) → ℕ)
    (ha : ∀ c w, fresh c.1 c.2.1 w → (A c w:ℝ) ≤ (overhead n:ℝ)^3146 *
      rowSites P.layout (R.height c.1 c.2.1) c.2.1.2 w) :
    ((∑ c : R.Ballot, ∑ w ∈ univ.filter (fresh c.1 c.2.1), A c w : ℕ) : ℝ) ≤
      (overhead n:ℝ)^3166 * C := by
  have he' : (Fintype.card R.Ballot:ℝ) ≤ (overhead n:ℝ)^20 := by
    exact_mod_cast R.ballot_poly he
  rw [Nat.cast_sum,show 3166 = 20 + 3146 by decide,pow_add,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he' (by positivity))
  rw [← card_univ (α:=R.Ballot),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun c _ => ?_
  rw [Nat.cast_sum]
  apply le_trans (b := ∑ w ∈ univ.filter (fresh c.1 c.2.1),
    (overhead n:ℝ)^3146 * rowSites P.layout (R.height c.1 c.2.1) c.2.1.2 w)
  · exact sum_le_sum fun w hw => ha c w (mem_filter.mp hw).2
  rw [← mul_sum, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (ht c.1 c.2.1) (by positivity)

theorem setup_mask_price (h : Large s n) :
    (overhead n:ℝ)^3166 * (863*s.p 31999680) ≤ s.p 31999758 := by
  rw [mul_left_comm]
  have hu := (mul_le_mul_of_nonneg_right (h.cost 3166 (by decide))
    (s.nn 31999680)).trans_eq (s.mul _ _)
  have h₁ := s.step_le (show (1:ℤ)+31999680 < 31999682 by decide)
  have h₂ := s.step_le (show (31999682:ℤ) < 31999758 by decide)
  linarith only [h₁,h₂,hu,s.nn (1+31999680)]

theorem mask_double {C : ℝ} (hn : 0 ≤ C) :
    (overhead n:ℝ)^3166 * C + (overhead n:ℝ)^3166 * C ≤ (overhead n : ℝ)^3200 * C := by
  rw [← add_mul,← two_mul]
  have h₀ : (2:ℝ) ≤ overhead n := by
    exact_mod_cast (show 2 ≤ 2^20 by decide).trans (overhead_min n)
  apply mul_le_mul_of_nonneg_right _ hn
  refine (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (overhead_real _) (by decide)

end
end SFM.LiveProgress.Reset.Design
