module

public import SFM.InternalPricePatchBill

/-!
# Sparse calibration invoice after a change of local support

The sublist proof preserves the admissible menu and all bounds on
individual instructions. The number of retained letters and their
calibration price are charged to local labels alone.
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

theorem patchActs_length (j : Entries V κ n) (i : R.Groups j)
    (w : Rows (n^2)) (a z : Fin (repeats n))
    (marks : Finset (Fin (R.rowLabels P j i w).length))
    (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (hb : (b:ℝ) ≤ (overhead n:ℝ)^32) :
    ((R.patchActs P Y S hc hs x old j i w a z marks).length:ℝ) ≤
      (overhead n:ℝ)^3146 * (marks.card + 1) := by
  by_cases hv : Nonempty (Region (R.height j i) i.2 w P.layout.q)
  · let v := Classical.choice hv
    have hi : Fintype.card P.Index ≤ n := by
      rw [Fintype.card_coe]
      exact card_image_le.trans (card_univ.le.trans hs)
    have hu : R.height j i / (R.height j i / b) ≤ (overhead n:ℝ)^32 := by
      rw [div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ (R.sparseBands P j i).positive.ne']
      exact hb
    rw [R.patchActs_eq P Y S hc hs x old j i w a z marks v]
    erw [List.length_map]
    have he := (R.rowCanon P Y S hc hs x old j i w a z).patch_size marks
      (Nat.cast_le.mpr (h.sparse_pool hm hi R.tick)) hu
    rw [Nat.cast_add,Nat.cast_one] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (overhead_real _) (by decide)) (by positivity))
  rw [patchActs,dite_eq_right hv,List.length_nil,Nat.cast_zero]
  positivity

include he hb hn hC hχ in
theorem patchPool_length (h : Large s n) (hm : Fintype.card V ≤ n+2) :
    ((R.patchPool P Y S hc hs x old fresh χ).length:ℝ) ≤
      (overhead n:ℝ)^3199 * C := by
  have eq : (R.patchPool P Y S hc hs x old fresh χ).length =
      ∑ c : R.Ballot, ∑ w ∈ univ.filter (fresh c.1 c.2.1),
        (R.patchActs P Y S hc hs x old c.1 c.2.1 w c.2.2.1 c.2.2.2
          (χ c.1 c.2.1 w c.2.2.1 c.2.2.2)).length := by
    rw [patchPool,Install.size]
    refine sum_congr rfl fun c _ => ?_
    rw [Install.size,sum_filter]
    refine sum_congr rfl fun w _ => ?_
    rw [patchAction]
    split <;> rfl
  rw [eq]
  exact R.sum_marks P fresh χ he hb hn hC hχ _ fun c w _ =>
    R.patchActs_length P Y S hc hs x old c.1 c.2.1 w c.2.2.1 c.2.2.2 _ h hm hb

structure PatchInvoice (G : Global n) (C : ℝ) : Prop where
  fits : Schedule.Fits (R.patchPool P Y S hc hs x old fresh χ) G
  cost : (Schedule.cost (R.patchPool P Y S hc hs x old fresh χ) n:ℝ) ≤ s.p 31999839
  steps : ((R.patchPool P Y S hc hs x old fresh χ).length:ℝ) ≤ s.p 31999824
  price : (Schedule.cost (R.patchPool P Y S hc hs x old fresh χ) n:ℝ) ≤
    (overhead n:ℝ)^3199 * C

theorem patch_invoice (G : Global n) (C : ℝ) (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (hk : ((univ.image H.q).card : ℝ) ≤ 863*s.p 31999680)
    (he : Fintype.card (Entries V κ n) ≤ overhead n^16) (hg : G.Sized)
    (hw : Parameters.capacity n ≤ G.bound) (hb : (b:ℝ) ≤ (overhead n:ℝ)^32)
    (hn : 0 ≤ C) (hC : R.PatchLoads P fresh C) (hχ : R.MarkCount P fresh χ b)
    (hu : C ≤ s.p 31999750) :
    R.PatchInvoice P Y S hc hs x old fresh χ G C := by
  obtain ⟨B⟩ := R.trial_invoice P Y S hc hs x old (fun _ => ∅) G h hm hk he hg hw
  have hs' := R.patchPool_sub P Y S hc hs x old fresh χ
  have hl := R.patchPool_length P Y S hc hs x old fresh χ he hb hn hC hχ h hm
  have hp := R.patchPool_cost P Y S hc hs x old fresh χ he hb hn hC hχ h hm
  have hv : (overhead n:ℝ)^3199 * C ≤ s.p (1+31999750) :=
    (mul_le_mul (h.cost 3199 (by decide)) hu hn (s.nn _)).trans_eq (s.mul _ _)
  exact ⟨B.fits.portion hs',hp.trans (hv.trans (s.mono (by decide))),
    hl.trans (hv.trans (s.mono (by decide))),hp⟩

end
end SFM.LiveProgress.Reset.Design
