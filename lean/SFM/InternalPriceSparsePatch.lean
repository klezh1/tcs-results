module

public import SFM.RelativeGainThresholds
public import SFM.SparseRowWord
public import SFM.EpochCountsMaskPrice

/-!
# Comparison repair for one physical sparse trial

The mark set is on the ordered list of labels of the enlarged row. We
calibrate only marked nodes and the terminal comparisons. Empty rows
do not require a choice of a dummy label.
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

variable (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2))
    (a z : Fin (repeats n))

abbrev rowLabels := selected (R.height j i) i.2 w P.layout.q P.layout.order

abbrev rowCanon :=
  (Y j).ordinal i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
    (x j i w a).1 (x j i w a).2 (old j i w z)

abbrev rowPort (v : Region (R.height j i) i.2 w P.layout.q) :=
  Repair.Port.window P.layout.A (R.height j i) (number i.2 w) P.layout.q
    P.layout.order (Sparse.reference P.layout hs).all (Sparse.reference P.layout hs).nodup v

variable (χ : Finset (Fin (R.rowLabels P j i w).length))

def patchActs :=
  if h : Nonempty (Region (R.height j i) i.2 w P.layout.q) then
    ((R.rowCanon P Y S hc hs x old j i w a z).patch χ).map
      (fun I => ((R.rowPort P hs j i w (Classical.choice h)).push I).anchor)
  else []

theorem patchActs_eq (v : Region (R.height j i) i.2 w P.layout.q) :
    R.patchActs P Y S hc hs x old j i w a z χ =
      ((R.rowCanon P Y S hc hs x old j i w a z).patch χ).map
        (fun I => ((R.rowPort P hs j i w v).push I).anchor) := by
  rw [patchActs,dite_eq_left (show Nonempty (Region (R.height j i) i.2 w P.layout.q) from ⟨v⟩)]
  rfl

theorem patchActs_sub :
    (R.patchActs P Y S hc hs x old j i w a z χ).Sublist
      (R.trialJob P Y S hc hs x old j i w a z).T.acts := by
  by_cases hv : Nonempty (Region (R.height j i) i.2 w P.layout.q)
  · let v := Classical.choice hv
    rw [R.patchActs_eq P Y S hc hs x old j i w a z χ v,trialJob,
      (Y j).ordinal_acts i w (R.prepared P j i S hc) (Sparse.reference P.layout hs)
        (x j i w a).1 (x j i w a).2 (old j i w z) v]
    exact ((R.rowCanon P Y S hc hs x old j i w a z).patch_sublist χ).map _
  rw [patchActs,dite_eq_right hv]
  exact List.nil_sublist _

theorem patchActs_cost (h : Large s n) (hm : Fintype.card V ≤ n+2)
    (hb : (b:ℝ) ≤ (overhead n:ℝ)^32) :
    (Schedule.cost (R.patchActs P Y S hc hs x old j i w a z χ) n:ℝ) ≤
      (overhead n:ℝ)^3146 * (χ.card + 1) := by
  by_cases hv : Nonempty (Region (R.height j i) i.2 w P.layout.q)
  · let v := Classical.choice hv
    have hi : Fintype.card P.Index ≤ n := by
      rw [Fintype.card_coe]
      exact card_image_le.trans (card_univ.le.trans hs)
    have hu : R.height j i / (R.height j i / b) ≤ (overhead n:ℝ)^32 := by
      rw [div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ (R.sparseBands P j i).positive.ne']
      exact hb
    rw [R.patchActs_eq P Y S hc hs x old j i w a z χ v]
    exact (R.rowCanon P Y S hc hs x old j i w a z).physical_price χ
      (Nat.cast_le.mpr (h.sparse_pool hm hi R.tick)) hu (R.rowPort P hs j i w v)
  rw [patchActs,dite_eq_right hv]
  simp only [Schedule.cost,List.map_nil,List.sum_nil,Nat.cast_zero]
  positivity

end
end SFM.LiveProgress.Reset.Design
