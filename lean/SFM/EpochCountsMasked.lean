module

public import SFM.EpochCountsMaskCount
public import SFM.EpochCountsMaskPrice

/-!
# Buying just the selected sparse windows

The full position count controls the alphabet of the lottery, while
the sharper bound supported by the mask controls the price actually paid.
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

theorem masked_invoice (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (hk : ((univ.image H.q).card : ℝ) ≤ 863*s.p 31999680)
    (he : Fintype.card (Entries V κ n) ≤ overhead n^16) (hg : G.Sized)
    (hw : Parameters.capacity n ≤ G.bound) (hb : (b:ℝ) ≤ (overhead n:ℝ)^32)
    (hn : 0 ≤ C) (hC : R.Loads P fresh C) :
    Nonempty (R.MaskedInvoice P Y S hc hs x old proj G fresh C) := by
  obtain ⟨B⟩ := R.trial_invoice P Y S hc hs x old proj G h hm hk he hg hw
  have hL (c : R.Ballot) (w : Rows (n^2)) :=
    B.receipts c.1 c.2.1 w c.2.2.1 c.2.2.2
  choose l hl _ using hL
  let acts := R.maskPool P Y S hc hs x old fresh
  let fixed := univ.toList.flatMap fun c : R.Ballot =>
    (univ.filter (fresh c.1 c.2.1)).toList.flatMap (l c)
  have enough (v : ℝ) (hv : 0 ≤ v) (hv' : R.Loads P fresh v) :
      (acts.length:ℝ) ≤ (overhead n:ℝ)^3166 * v ∧
      (Schedule.cost acts n:ℝ) ≤ (overhead n:ℝ)^3166 * v ∧
      (fixed.length:ℝ) ≤ (overhead n:ℝ)^3166 * v := by
    have H := R.sum_rows P fresh he hv hv'
    have Q := R.sparse_price P Y S hc hs x old h hm hb
    refine ⟨?_,?_,?_⟩
    · simp only [acts,maskPool,Install.size,List.length_flatMap,sum_map_toList]
      exact H _ (fun c w _ => (Q c w).1)
    · simp only [acts,maskPool,Install.cost_pool,Install.cost_flat,sum_map_toList]
      exact H _ (fun c w _ => (Q c w).2.1)
    · simp only [fixed,List.length_flatMap,sum_map_toList]
      exact H _ (fun c w _ => (Nat.cast_le.mpr (hl c w).1).trans (Q c w).2.2)
  have ha := enough _ (mul_nonneg (by norm_num) (s.nn _)) (R.all_loads P fresh hk)
  have hb' := enough C hn hC
  have hs' := setup_mask_price h
  have hr := R.mask_sub P Y S hc hs x old fresh
  have hv : (overhead n:ℝ)^3166 * (863*s.p 31999680) ≤ n :=
    hs'.trans ((s.mono (show (31999758:ℤ) ≤ 32000000 by decide)).trans_eq (s.unit.trans h.actual))
  refine ⟨⟨fixed,?_,ha.1.trans (hs'.trans (s.mono (by decide))),
    ha.2.1.trans (hs'.trans (s.mono (by decide))),ha.2.2.trans hs',
    (add_le_add hb'.2.2 hb'.2.1).trans (mask_double hn),?_⟩⟩
  · exact ⟨B.fits.input,hg,hw,(Nat.cast_le.mp (ha.1.trans hv)).trans (Nat.le_self_pow (by decide) _),
      (Nat.cast_le.mp (ha.2.1.trans hv)).trans G.ground_le,
      fun I hi => B.fits.steps I (hr hi),fun I hi => B.fits.heights I (hr hi)⟩
  · intro j i w hf a z
    let c : R.Ballot := ⟨j,i,a,z⟩
    exact ⟨l c w,hl c w,fun _ hi => List.mem_flatMap.mpr ⟨c,mem_toList.mpr (mem_univ _),
      List.mem_flatMap.mpr ⟨w,mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,hf⟩),hi⟩⟩⟩

end
end SFM.LiveProgress.Reset.Design
