module

public import SFM.InternalPriceCommonPool
public import SFM.EpochCountsMaskCount

/-!
# Billing only the selected positions of the retained comparison families

The profile of all center positions controls the absolute dimensions.
The fresh row budget can therefore be larger or smaller than the absolute
count without changing the argument.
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

variable (fresh : R.FreshRows) (G : Global n) (C : ℝ)

structure CommonInvoice : Prop where
  fits : Schedule.Fits (R.commonPool P Y S hc hs x old fresh) G
  cost : (Schedule.cost (R.commonPool P Y S hc hs x old fresh) n:ℝ) ≤ s.p 31999839
  steps : ((R.commonPool P Y S hc hs x old fresh).length:ℝ) ≤ s.p 31999824
  price : (Schedule.cost (R.commonPool P Y S hc hs x old fresh) n:ℝ) ≤
    (overhead n:ℝ)^3166 * C

theorem common_invoice (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (hk : ((univ.image H.q).card : ℝ) ≤ 863*s.p 31999680)
    (he : Fintype.card (Entries V κ n) ≤ overhead n^16) (hg : G.Sized)
    (hw : Parameters.capacity n ≤ G.bound) (hb : (b:ℝ) ≤ (overhead n:ℝ)^32)
    (hn : 0 ≤ C) (hC : R.Loads P fresh C) :
    R.CommonInvoice P Y S hc hs x old fresh G C := by
  let acts := R.commonPool P Y S hc hs x old fresh
  have enough (v : ℝ) (hv : 0 ≤ v) (hv' : R.Loads P fresh v) :
      (acts.length:ℝ) ≤ (overhead n:ℝ)^3166 * v ∧
      (Schedule.cost acts n:ℝ) ≤ (overhead n:ℝ)^3166 * v := by
    have A := R.sum_rows P fresh he hv hv'
    have Q := R.commonAction_cost P Y S hc hs x old h hm hb
    constructor
    · simp only [acts,commonPool,Install.size,List.length_flatMap,sum_map_toList]
      exact A _ (fun c w _ => (Q c w).1)
    · simp only [acts,commonPool,Install.cost_pool,Install.cost_flat,sum_map_toList]
      exact A _ (fun c w _ => (Q c w).2)
  have ha := enough _ (mul_nonneg (by norm_num) (s.nn _)) (R.all_loads P fresh hk)
  have hv : (overhead n:ℝ)^3166 * (863*s.p 31999680) ≤ n :=
    (setup_mask_price h).trans
      ((s.mono (show (31999758:ℤ) ≤ 32000000 by decide)).trans_eq (s.unit.trans h.actual))
  have hr := R.commonPool_steps P Y S hc hs x old fresh h
  refine ⟨?_,ha.2.trans ((setup_mask_price h).trans (s.mono (by decide))),
    ha.1.trans ((setup_mask_price h).trans (s.mono (by decide))),(enough C hn hC).2⟩
  exact ⟨lt_of_lt_of_le (by decide) (Sparse.SceneScale.large h.actual),hg,hw,
    (Nat.cast_le.mp (ha.1.trans hv)).trans (Nat.le_self_pow (by decide) _),
    (Nat.cast_le.mp (ha.2.trans hv)).trans G.ground_le,
    fun I hi => (hr I hi).1,fun I hi => (hr I hi).2⟩

variable {f : Ω → Addr n → ℝ} {ρ : RestrictionAudit.Labels (Fin n) α}
    {l : List (Addr n)} {rows : Finset Ω} {fresh : R.FreshRows}

theorem commonActs_funded (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
    (hf : fresh j i w) (hp : Funded P f ρ l rows (R.commonPool P Y S hc hs x old fresh))
    (a z : Fin (repeats n)) (hr : R.height j i ≤ s.n ^ ((-1:ℝ)/3)) :
    Funded P f ρ l rows (R.commonActs P Y S hc hs x old j i w a z hr) :=
  hp.restrict (R.commonPool_mem P Y S hc hs x old fresh j i w hf a z hr)
    (List.Subset.refl _) (Subset.refl _)

end
end SFM.LiveProgress.Reset.Design
