module

public import SFM.InternalPriceCommonPort
public import SFM.InternalPricePatchFund

/-!
# Installing the retained words over every trial of a marked family

Only fine rows have persistent comparison data. The apparatus can
accept any family of selected rows, since on coarse rows its common
schedule is empty.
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

variable (fresh : R.FreshRows)

def commonAction (c : R.Ballot) (w : Rows (n^2)) :=
  if h : R.height c.1 c.2.1 ≤ s.n ^ ((-1:ℝ)/3) then
    R.commonActs P Y S hc hs x old c.1 c.2.1 w c.2.2.1 c.2.2.2 h
  else []

def commonPool :=
  Install.pool fun c : R.Ballot =>
    (univ.filter (fresh c.1 c.2.1)).toList.flatMap (R.commonAction P Y S hc hs x old c)

theorem commonPool_mem (j : Entries V κ n) (i : R.Groups j)
    (w : Rows (n^2)) (hw : fresh j i w) (a z : Fin (repeats n))
    (hr : R.height j i ≤ s.n ^ ((-1:ℝ)/3)) :
    R.commonActs P Y S hc hs x old j i w a z hr ⊆ R.commonPool P Y S hc hs x old fresh := by
  intro I hI
  refine (Install.member I).mpr ⟨⟨j,i,a,z⟩,List.mem_flatMap.mpr
    ⟨w,mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,hw⟩),?_⟩⟩
  simpa only [commonAction,dite_eq_left hr] using hI

theorem commonPool_steps (h : Large s n) (I : Instruction α P.Index)
    (hi : I ∈ R.commonPool P Y S hc hs x old fresh) :
    Fintype.card I.X * I.passes + 2 ≤ n^64 ∧ I.Capped n := by
  obtain ⟨⟨j,i,a,z⟩,ht⟩ := (Install.member I).mp hi
  obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp ht
  simp only [commonAction,commonActs] at hw
  split at hw
  · rename_i hr
    split at hw
    · rename_i hv
      exact (R.commonRow P Y S hc hs x old j i w a z hr).projected_steps
        (R.rowPort P hs j i w (Classical.choice hv)) h I hw
    · exact (List.not_mem_nil hw).elim
  · exact (List.not_mem_nil hw).elim

theorem common_positions (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
    (a z : Fin (repeats n)) (hr : R.height j i ≤ s.n ^ ((-1:ℝ)/3)) :
    (R.commonRow P Y S hc hs x old j i w a z hr).scene.positions
      (List.finRange (R.rowLabels P j i w).length) =
      rowSites P.layout (R.height j i) i.2 w := by
  let l := R.rowLabels P j i w
  change ((List.finRange l.length).map (P.layout.q ∘ l.get)).toFinset.card =
    (l.map P.layout.q).toFinset.card
  rw [← List.map_map,List.map_get_finRange]

theorem commonAction_cost (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (hb : (b:ℝ) ≤ (overhead n:ℝ)^32) (c : R.Ballot) (w : Rows (n^2)) :
    let t := (overhead n:ℝ)^3146 * rowSites P.layout (R.height c.1 c.2.1) c.2.1.2 w
    ((R.commonAction P Y S hc hs x old c w).length:ℝ) ≤ t ∧
      (Schedule.cost (R.commonAction P Y S hc hs x old c w) n:ℝ) ≤ t := by
  obtain ⟨j,i,a,z⟩ := c
  simp only [commonAction,commonActs]
  split
  · rename_i hr
    split
    · rename_i hv
      have hi : Fintype.card P.Index ≤ n := by
        rw [Fintype.card_coe]
        exact card_image_le.trans (card_univ.le.trans hs)
      have hu : R.height j i / (R.height j i / b) ≤ (overhead n:ℝ)^32 := by
        rw [div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ (R.sparseBands P j i).positive.ne']
        exact hb
      rw [← R.common_positions P Y S hc hs x old j i w a z hr]
      exact (R.commonRow P Y S hc hs x old j i w a z hr).projected_price
        (R.rowPort P hs j i w (Classical.choice hv))
        (Nat.cast_le.mpr (h.sparse_pool hm hi R.tick)) hu
    · simp only [Schedule.cost,List.map_nil,List.sum_nil,List.length_nil,Nat.cast_zero]
      constructor <;> positivity
  · simp only [Schedule.cost,List.map_nil,List.sum_nil,List.length_nil,Nat.cast_zero]
    constructor <;> positivity

end
end SFM.LiveProgress.Reset.Design
