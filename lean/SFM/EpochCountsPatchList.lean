module

public import SFM.InternalPricePatchBill

/-!
# Deterministic purchases on refreshed rows

A row can be charged to all occupied positions or only to the newly
marked labels. The two prices use the same actual list of addresses,
including all candidate pairs.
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

abbrev ReadList := ∀ (j : Entries V κ n), R.Groups j → Rows (n^2) →
  Fin (repeats n) → Fin (repeats n) → Finset (Addr n)

variable (fresh : R.FreshRows) (χ : R.Marks P) (D : R.ReadList)

def readList : List (Addr n) :=
  univ.toList.flatMap fun c : R.Ballot =>
    (univ.filter (fresh c.1 c.2.1)).toList.flatMap fun w =>
      (D c.1 c.2.1 w c.2.2.1 c.2.2.2).toList

theorem readList_mem (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2)) (hf : fresh j i w)
    (a z : Fin (repeats n)) : D j i w a z ⊆ (R.readList fresh D).toFinset := by
  intro y hy
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨⟨j,i,a,z⟩,mem_toList.mpr (mem_univ _),
    List.mem_flatMap.mpr ⟨w,mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,hf⟩),mem_toList.mpr hy⟩⟩)

theorem readList_count :
    (R.readList fresh D).length = ∑ c : R.Ballot, ∑ w ∈ univ.filter (fresh c.1 c.2.1),
      (D c.1 c.2.1 w c.2.2.1 c.2.2.2).card := by
  simp only [readList,List.length_flatMap,sum_map_toList,length_toList]

variable (he : Fintype.card (Entries V κ n) ≤ overhead n^16)
    (hb : (b:ℝ) ≤ (overhead n:ℝ)^32) {C : ℝ} (hn : 0 ≤ C)

include he hn

theorem readList_full (hC : R.Loads P fresh C)
    (hd : ∀ j i w, fresh j i w → ∀ a z,
      ((D j i w a z).card:ℝ) ≤ (overhead n:ℝ)^3146 *
        rowSites P.layout (R.height j i) i.2 w) :
    ((R.readList fresh D).length:ℝ) ≤ (overhead n:ℝ)^3166 * C := by
  rw [readList_count]
  exact R.sum_rows P fresh he hn hC _
    (fun c w hw => hd c.1 c.2.1 w hw c.2.2.1 c.2.2.2)

include hb in
theorem readList_patch (hC : R.PatchLoads P fresh C)
    (hχ : R.MarkCount P fresh χ b)
    (hd : ∀ j i w, fresh j i w → ∀ a z,
      ((D j i w a z).card:ℝ) ≤ (overhead n:ℝ)^3146 *
        (((χ j i w a z).card:ℝ) + 1)) :
    ((R.readList fresh D).length:ℝ) ≤ (overhead n:ℝ)^3199 * C := by
  rw [readList_count]
  exact R.sum_marks P fresh χ he hb hn hC hχ _
    (fun c w hw => hd c.1 c.2.1 w hw c.2.2.1 c.2.2.2)

omit he hn in
theorem readList_limit {v : ℝ} (h : Large s n)
    (hC : C ≤ s.p 31999750) {d : ℕ} (hd : d ≤ 8192)
    (hv : v ≤ (overhead n:ℝ)^d*C) : v ≤ s.p 31999757 :=
  hv.trans ((mul_le_mul_of_nonneg_left hC (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (h.cost _ hd) (s.nn _)).trans
      ((s.mul _ _).trans_le (s.mono (by decide)))))

end
end SFM.LiveProgress.Reset.Design
