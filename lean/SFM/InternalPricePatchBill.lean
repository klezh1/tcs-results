module

public import SFM.InternalPricePatchPool

/-!
# The number of comparisons that must be bought again

A refreshed row has at least one active label. That label pays for
the thresholds and terminals. We sum across rows before paying the
multiplicity of trials.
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
  (Y : R.Plans P) (S : Sparse.Subdivision s b)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1)
  (hs : Fintype.card α ≤ n)
  (x : R.Samples P Y) (old : R.Phases)

variable (fresh : R.FreshRows) (χ : R.Marks P)
    (he : Fintype.card (Entries V κ n) ≤ overhead n ^ 16)
    (hb : (b:ℝ) ≤ (overhead n:ℝ)^32) {C : ℝ} (hn : 0 ≤ C)
    (hC : R.PatchLoads P fresh C) (hχ : R.MarkCount P fresh χ b)

omit [DecidableEq V] in
private theorem absorb_row {r t : ℕ} (hr : 0 < r)
    (ht : t ≤ r + (3*(2*b+1)+2)) (hb : (b:ℝ) ≤ (overhead n:ℝ)^32) :
    (t:ℝ)+1 ≤ (overhead n:ℝ)^33*r := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ht' : (t:ℝ) ≤ r + (3*(2*(b:ℝ)+1)+2) := by exact_mod_cast ht
  have ho : (13:ℝ) ≤ overhead n := by
    exact_mod_cast (show 13 ≤ 2^20 by decide).trans (overhead_min n)
  have hs : (1:ℝ) ≤ (overhead n:ℝ)^32 := one_le_pow₀ (overhead_real n)
  have hs' := le_mul_of_one_le_right (show (0:ℝ) ≤ (overhead n:ℝ)^32 by positivity) hr'
  have ht'' := le_mul_of_one_le_left (Nat.cast_nonneg r) hs
  rw [show 33 = 32+1 by decide,pow_succ',mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ho (by positivity))
  linarith only [ht',hr',hs,hs',ht'',hb]

include he hb hn hC hχ in
theorem sum_marks (A : R.Ballot → Rows (n^2) → ℕ)
    (ha : ∀ c w, fresh c.1 c.2.1 w → (A c w:ℝ) ≤ (overhead n:ℝ)^3146 *
      ((χ c.1 c.2.1 w c.2.2.1 c.2.2.2).card + 1)) :
    ((∑ c : R.Ballot, ∑ w ∈ univ.filter (fresh c.1 c.2.1), A c w : ℕ):ℝ) ≤
      (overhead n:ℝ)^3199 * C := by
  have he' : (Fintype.card R.Ballot:ℝ) ≤ (overhead n:ℝ)^20 := by
    exact_mod_cast R.ballot_poly he
  rw [Nat.cast_sum,show 3199 = 20 + 3179 by decide,pow_add,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he' (by positivity))
  rw [← card_univ (α:=R.Ballot),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun c _ => ?_
  rw [Nat.cast_sum]
  refine le_trans (b := ∑ w ∈ univ.filter (fresh c.1 c.2.1),
    (overhead n:ℝ)^3179 * (R.rowSupport P c.1 c.2.1 w).card) ?_ ?_
  · refine sum_le_sum fun w hw => ?_
    have hf := (mem_filter.mp hw).2
    have hr := card_pos.mpr (hC.positive c.1 c.2.1 w hf)
    have ht := hχ c.1 c.2.1 w hf c.2.2.1 c.2.2.2
    rw [show 3179 = 3146+33 by decide,pow_add,mul_assoc]
    exact (ha c w hf).trans (mul_le_mul_of_nonneg_left (absorb_row hr ht hb) (by positivity))
  rw [← mul_sum,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (hC.total c.1 c.2.1) (by positivity)

include he hb hn hC hχ in
theorem patchPool_cost (h : Large s n) (hm : Fintype.card V ≤ n+2) :
    (Schedule.cost (R.patchPool P Y S hc hs x old fresh χ) n:ℝ) ≤
      (overhead n:ℝ)^3199 * C := by
  rw [R.patchPool_cost_eq]
  exact R.sum_marks P fresh χ he hb hn hC hχ _ fun c w _ =>
    R.patchActs_cost P Y S hc hs x old c.1 c.2.1 w c.2.2.1 c.2.2.2 _ h hm hb

end
end SFM.LiveProgress.Reset.Design
