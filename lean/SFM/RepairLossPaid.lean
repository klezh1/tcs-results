module

public import SFM.RepairLossPatch

/-!
# Actual price and coverage of the repaired trial

The proof uses the ordinal comparison plan of the current row itself.
At fine periods the bank supplies the tie endpoints left out of this
purchase. At coarse periods every unmarked stretch is already ordered.
If the row is empty the design has the zero public score.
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
  (x : R.Samples P Y) (old : R.Phases) (proj : Finset α → Addr n)
  (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2)) (a z : Fin (repeats n))

local notation "K₀" => R.rowCanon P Y S hc hs x old j i w a z
local notation "J₀" => R.trialJob P Y S hc hs x old j i w a z
local notation "χ₀" => R.rowMarks P Y S hc hs x old j i w a z
local notation "F₀" => R.rowLabels P j i w
local notation "T₀" => Region (R.height j i) (Prod.snd i) w P.layout.q

private theorem charge (M g c : ℕ) (hm : M ≤ (2*c+2)*(g+1) + 4)
    (hg : (g:ℝ) ≤ (overhead n:ℝ)^1057) :
    (M:ℝ) ≤ (overhead n:ℝ)^3146 * (c + 1) := by
  have ho : (8:ℝ) ≤ overhead n := by
    exact_mod_cast (show 8 ≤ 2^20 by decide).trans (overhead_min n)
  have ht := mul_le_mul_of_nonneg_right ho (pow_nonneg (Nat.cast_nonneg (overhead n)) 1057)
  rw [← pow_succ'] at ht
  have hu : (1:ℝ) ≤ (overhead n:ℝ)^1057 := one_le_pow₀ (overhead_real n)
  have hp : 2*((g:ℝ)+1)+4 ≤ (overhead n:ℝ)^3146 := by
    refine le_trans ?_ (pow_le_pow_right₀ (overhead_real n) (show 1057+1 ≤ 3146 by decide))
    linarith only [ht,hg,hu]
  refine (Nat.cast_le.mpr hm).trans ?_
  push_cast
  have he := mul_le_mul_of_nonneg_right hp (show 0 ≤ (c:ℝ)+1 by positivity)
  linarith only [he,Nat.cast_nonneg (α := ℝ) c]

theorem patchInvoice_price (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (hb : (b:ℝ) ≤ (overhead n:ℝ)^32) :
    ((R.patchInvoice P Y S hc hs x old proj j i w a z).card:ℝ) ≤
      (overhead n:ℝ)^3146 * ((χ₀).card + 1) := by
  have hi : Fintype.card P.Index ≤ n := by
    rw [Fintype.card_coe]
    exact card_image_le.trans (card_univ.le.trans hs)
  have hu : R.height j i / (R.height j i / b) ≤ (overhead n:ℝ)^32 := by
    rw [div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ (R.sparseBands P j i).positive.ne']
    exact hb
  exact charge _ _ _ (R.patchInvoice_card P Y S hc hs x old proj j i w a z)
    (Install.poly_keys (K₀).scene (Nat.cast_le.mpr (h.sparse_pool hm hi R.tick)) hu)

theorem patchInvoice_total (fresh : R.FreshRows) (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (he : Fintype.card (Entries V κ n) ≤ overhead n^16)
    (hb : (b:ℝ) ≤ (overhead n:ℝ)^32) {C : ℝ} (hn : 0 ≤ C) (hC : R.PatchLoads P fresh C) :
    ((R.readList fresh (R.patchInvoice P Y S hc hs x old proj)).length : ℝ) ≤
      (overhead n:ℝ)^3199 * C :=
  R.readList_patch P fresh _ _ he hb hn hC (R.mark_count P Y S hc hs x old fresh)
    fun j i w _ a z => R.patchInvoice_price P Y S hc hs x old proj j i w a z h hm hb

set_option maxHeartbeats 650000 in
theorem patchInvoice_receipt (h : Large s n) (hm : Fintype.card V ≤ n+2)
    {G : Global n} (ht : Schedule.Fits (J₀).T.acts G) {paid : List (Addr n)}
    (hp : R.patchInvoice P Y S hc hs x old proj j i w a z ⊆ paid.toFinset)
    (hb : R.fixedBank P Y S hc hs x old proj j i w a z ⊆ paid.toFinset) :
    ∃ reads, (J₀).ProxyReceipt b proj G reads ∧ reads ⊆ paid := by
  have hi : Fintype.card P.Index ≤ n := by
    rw [Fintype.card_coe]
    exact card_image_le.trans (card_univ.le.trans hs)
  by_cases hv : Nonempty T₀
  · let v := Classical.choice hv
    by_cases hr : R.height j i ≤ s.n ^ ((-1:ℝ)/3)
    · rw [R.patchInvoice_fine P Y S hc hs x old proj j i w a z hr v] at hp
      rw [R.fixedBank_eq P Y S hc hs x old proj j i w a z hr v] at hb
      have hu := (K₀).release_covered (R.rowPort P hs j i w v) proj
        (R.commonRow P Y S hc hs x old j i w a z hr).records
      exact (Y j).ordinal_ready i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
        (x j i w a).1 (x j i w a).2 (old j i w z) v proj G h S R.tick rfl
        (R.sparseBands P j i).period (R.height_bound j i) rfl (h.sparse_pool hm hi R.tick) ht
        (hu.trans (union_subset ((union_subset_iff.mp hp).1) hb)) (union_subset_iff.mp hp).2
    · rw [R.patchInvoice_coarse P Y S hc hs x old proj j i w a z hr v] at hp
      exact (Y j).coarse_ready i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
        (x j i w a).1 (x j i w a).2 (old j i w z) v proj G χ₀
        (R.ordered_row P Y S hc hs x old j i w a z hr) h S R.tick rfl
        (R.sparseBands P j i).period (R.height_bound j i) rfl (h.sparse_pool hm hi R.tick) ht
        (union_subset_iff.mp hp).1 (union_subset_iff.mp hp).2
  exact ⟨[],(J₀).proxy_empty b proj G S.positive rfl
    (Sparse.Board.Prepared.no_atoms hv _),List.nil_subset _⟩

end
end SFM.LiveProgress.Reset.Design
