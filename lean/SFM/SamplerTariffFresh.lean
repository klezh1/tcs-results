module

public import SFM.EpochCountsMasked

/-!
# Room in the sparse installation bounds

The fresh rows can use whichever is smaller, the incremental bound
or the global count of distinct positions. This leaves room to
concatenate the schedules for fresh and patched rows.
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

variable (x : R.Samples P Y) (old : R.Phases) (proj : Finset α → Addr n) (G : Global n)

variable (fresh : R.FreshRows) (C : ℝ)

private theorem fresh_price (h : Large s n) :
    (overhead n:ℝ)^3200 * (863*s.p 31999680) ≤ s.p 31999757 := by
  rw [mul_left_comm]
  have hu := (mul_le_mul_of_nonneg_right (h.cost 3200 (by decide))
    (s.nn 31999680)).trans_eq (s.mul _ _)
  have h₁ := s.step_le (show (1:ℤ)+31999680 < 31999682 by decide)
  have h₂ := s.step_le (show (31999682:ℤ) < 31999757 by decide)
  linarith only [h₁,h₂,hu,s.nn (1+31999680)]

theorem tight_invoice (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (hk : ((univ.image H.q).card : ℝ) ≤ 863*s.p 31999680)
    (he : Fintype.card (Entries V κ n) ≤ overhead n^16) (hg : G.Sized)
    (hw : Parameters.capacity n ≤ G.bound) (hb : (b:ℝ) ≤ (overhead n:ℝ)^32)
    (hn : 0 ≤ C) (hC : R.Loads P fresh C) :
    ∃ I : R.MaskedInvoice P Y S hc hs x old proj G fresh C,
      ((R.maskPool P Y S hc hs x old fresh).length:ℝ) ≤ s.p 31999824 ∧
      (Schedule.cost (R.maskPool P Y S hc hs x old fresh) n:ℝ) ≤ s.p 31999839 ∧
      (I.fixed.length:ℝ) ≤ s.p 31999757 := by
  let v := 863*s.p 31999680
  have hv : 0 ≤ v := mul_nonneg (by norm_num) (s.nn _)
  have ha := R.all_loads P fresh hk
  have hmin : R.Loads P fresh (min C v) := fun j i => le_min (hC j i) (ha j i)
  obtain ⟨I⟩ := R.masked_invoice P Y S hc hs x old proj G fresh (min C v)
    h hm hk he hg hw hb (le_min hn hv) hmin
  have hp := I.price.trans (mul_le_mul_of_nonneg_left (min_le_left C v) (by positivity))
  have hf := I.price.trans ((mul_le_mul_of_nonneg_left (min_le_right C v)
    (by positivity : 0 ≤ (overhead n:ℝ)^3200)).trans (fresh_price h))
  refine ⟨⟨I.fixed,I.fits,I.steps,I.cost,I.bound,hp,I.receipts⟩,?_,?_,?_⟩
  · have H := R.sum_rows P fresh he hv ha
    have Q := R.sparse_price P Y S hc hs x old h hm hb
    simp only [maskPool,Install.size,List.length_flatMap,sum_map_toList]
    refine (H _ (fun c w _ => (Q c w).1)).trans ?_
    exact (setup_mask_price h).trans (s.mono (by decide))
  · exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
      (hf.trans (s.mono (by decide)))
  · exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hf

end
end SFM.LiveProgress.Reset.Design
