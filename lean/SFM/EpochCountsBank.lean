module

public import SFM.EpochCountsPatchList
public import SFM.SparsePatchMarks
public import SFM.RepairLossCanon

/-!
# Deterministic price registers of a retained sparse row

Only fine periods retain a bank of tie prefixes. Coarse periods and
empty windows buy no such addresses.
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

variable (x : R.Samples P Y) (old : R.Phases) (proj : Finset α → Addr n)

def fixedBank : R.ReadList := fun j i w a z =>
  if hr : R.height j i ≤ s.n ^ ((-1:ℝ)/3) then
    if hv : Nonempty (Region (R.height j i) i.2 w P.layout.q) then
      (R.commonRow P Y S hc hs x old j i w a z hr).deposit
        (R.rowPort P hs j i w (Classical.choice hv)) proj
    else ∅
  else ∅

variable (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2)) (a z : Fin (repeats n))
    (hr : R.height j i ≤ s.n ^ ((-1:ℝ)/3))

theorem fixedBank_eq (v : Region (R.height j i) i.2 w P.layout.q) :
    R.fixedBank P Y S hc hs x old proj j i w a z =
      (R.commonRow P Y S hc hs x old j i w a z hr).deposit (R.rowPort P hs j i w v) proj := by
  rw [fixedBank,dite_eq_left hr,dite_eq_left
    (show Nonempty (Region (R.height j i) i.2 w P.layout.q) from ⟨v⟩)]
  rfl

theorem common_positions :
    (R.commonRow P Y S hc hs x old j i w a z hr).scene.positions
      (List.finRange (R.rowLabels P j i w).length) =
      rowSites P.layout (R.height j i) i.2 w := by
  let L := R.rowLabels P j i w
  change (Runs.occupied (P.layout.q ∘ L.get) (List.finRange L.length)).card =
    (Runs.occupied P.layout.q L).card
  rw [Runs.occupied,Runs.occupied,← List.map_map,List.map_get_finRange]

theorem bank_price (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (hb : (b:ℝ) ≤ (overhead n:ℝ)^32) :
    ((R.fixedBank P Y S hc hs x old proj j i w a z).card : ℝ) ≤
      (overhead n:ℝ)^3146 * rowSites P.layout (R.height j i) i.2 w := by
  unfold fixedBank
  split
  next hr =>
    split
    next hv =>
      let K := R.commonRow P Y S hc hs x old j i w a z hr
      have hi : Fintype.card P.Index ≤ n := by
        rw [Fintype.card_coe]
        exact card_image_le.trans (card_univ.le.trans hs)
      have hu : R.height j i / (R.height j i / b) ≤ (overhead n:ℝ)^32 := by
        rw [div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ (R.sparseBands P j i).positive.ne']
        exact hb
      have hk : (K.scene.keys.length : ℝ) ≤ (overhead n:ℝ)^1057 :=
        Install.poly_keys K.scene (Nat.cast_le.mpr (h.sparse_pool hm hi R.tick)) hu
      have hg : (K.scene.keys.length : ℝ) + 1 ≤ (overhead n:ℝ)^3146 := by
        have ho : (2:ℝ) ≤ overhead n := by
          exact_mod_cast (show 2 ≤ 2^20 by decide).trans (overhead_min n)
        have he := mul_le_mul_of_nonneg_right ho (pow_nonneg (Nat.cast_nonneg (overhead n)) 1057)
        rw [← pow_succ',two_mul] at he
        exact le_trans ((add_le_add hk (one_le_pow₀ (overhead_real n))).trans he)
          (pow_le_pow_right₀ (overhead_real n) (show 1057+1 ≤ 3146 by decide))
      have hp := K.deposit_card (R.rowPort P hs j i w (Classical.choice hv)) proj
      rw [← R.common_positions P Y S hc hs x old j i w a z hr]
      refine (Nat.cast_le.mpr hp).trans ?_
      rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm]
      exact mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)
    · simp only [card_empty,Nat.cast_zero]
      positivity
  · simp only [card_empty,Nat.cast_zero]
    positivity

theorem bank_total (fresh : R.FreshRows) (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (he : Fintype.card (Entries V κ n) ≤ overhead n^16)
    (hb : (b:ℝ) ≤ (overhead n:ℝ)^32) {C : ℝ} (hn : 0 ≤ C) (hC : R.Loads P fresh C) :
    ((R.readList fresh (R.fixedBank P Y S hc hs x old proj)).length : ℝ) ≤
      (overhead n:ℝ)^3166 * C :=
  R.readList_full P fresh _ he hn hC fun j i w _ a z =>
    R.bank_price P Y S hc hs x old proj j i w a z h hm hb

end
end SFM.LiveProgress.Reset.Design
