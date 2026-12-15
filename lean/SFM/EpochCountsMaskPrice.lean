module

public import SFM.EpochCountsMask
public import SFM.InternalPricePolylog

/-!
# Sparse instruction and measurement prices on a single segment
-/

@[expose] public section
namespace SFM.Sparse.Board.Job
open Finset BaseField FiniteMenu InformationCost InternalPrice
open scoped Classical
noncomputable section

variable {ι Y Z V : Type} [Fintype ι] [Fintype Y] [Fintype Z] [DecidableEq V]
    {s : Budget.Scale} {n : ℕ} {u r C : ℝ} {D : ι → ι → ℝ} {q : ι → ℝ}
    {A : ι → Finset V} {pre : Finset V} {L : List ι}
    (J : Job Y Z s n r u C D q A pre L)

theorem poly_price (h : Large s n)
    (hg : (J.S.keys.length : ℝ) ≤ (overhead n:ℝ)^1057) :
    let t := (overhead n:ℝ)^3146 * J.S.positions L
    (J.T.acts.length:ℝ) ≤ t ∧ (Schedule.cost J.T.acts n : ℝ) ≤ t ∧ (J.bill:ℝ) ≤ t := by
  have he : J.S.positions L ≤ n := (J.S.positions_le _).trans
    (J.segment.size.trans_eq J.size)
  have hl : (J.T.acts.length:ℝ) ≤ (overhead n:ℝ)^2116 * J.S.positions L := by
    rcases Nat.eq_zero_or_pos (J.S.positions L) with hz|hz
    · rw [J.built.empty hz,List.length_nil,hz,Nat.cast_zero,mul_zero]
    exact (Nat.cast_le.mpr J.built.length).trans (Install.poly_work hz he hg)
  refine ⟨hl.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (overhead_real _) (by decide)) (Nat.cast_nonneg _)),?_,?_⟩
  · have hd := J.depth.trans_le (Nat.le_of_succ_le (h.depth_pool (show 5 ≤ 64 by decide)))
    refine (Install.poly_cost J.size hd J.built.ready).trans
      ((mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_)
    rw [← mul_assoc,← pow_add]
  · exact (Install.poly_invoice (J.S.positions L) hg).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (overhead_real _) (by decide)) (Nat.cast_nonneg _))

end
end SFM.Sparse.Board.Job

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



variable (x : R.Samples P Y) (old : R.Phases)

theorem sparse_price (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (hb : (b:ℝ) ≤ (overhead n:ℝ)^32) (c : R.Ballot) (w : Rows (n^2)) :
    let t := (overhead n:ℝ)^3146 * rowSites P.layout (R.height c.1 c.2.1) c.2.1.2 w
    ((R.actions P Y S hc hs x old c w).length:ℝ) ≤ t ∧
      (Schedule.cost (R.actions P Y S hc hs x old c w) n:ℝ) ≤ t ∧
      ((R.jobs P Y S hc hs x old c w).bill:ℝ) ≤ t := by
  let J := R.jobs P Y S hc hs x old c w
  have hi : Fintype.card P.Index ≤ n := by
    rw [Fintype.card_coe]
    exact card_image_le.trans (card_univ.le.trans hs)
  have hh : J.S.h / J.S.u ≤ (overhead n:ℝ)^32 := by
    have hp := (R.sparseBands P c.1 c.2.1).positive
    rw [J.height,J.pitch]
    change R.height c.1 c.2.1 / (R.height c.1 c.2.1 / b) ≤ _
    rw [div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ hp.ne']
    exact hb
  have hp := J.poly_price h (Install.poly_keys J.S
    (Nat.cast_le.mpr (h.sparse_pool hm hi R.tick)) hh)
  have he := FilterPilot.positions_eq P.layout J.S (number c.2.1.2 w)
    (R.height c.1 c.2.1) J.center
  dsimp only
  rw [rowSites,← he]
  exact hp

end
end SFM.LiveProgress.Reset.Design
