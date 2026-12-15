module
public import SFM.SparseCuts

/-! # Three shifted grids and the two distinguished thresholds -/

@[expose] public section
namespace SFM.Sparse.Cuts
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {q : α → ℝ} {u R : ℝ} {t N : ℕ} {b r x y : ℝ}

def all (q : α → ℝ) (N : ℕ) (b u r x y : ℝ) :=
  ((grid q N b u ∪ grid q N (b-r) u) ∪ grid q N (b+r) u) ∪
    ({(fun i => x < q i), fun i => y ≤ q i} : Finset (α → Prop))

theorem increasing : ∀ p ∈ all q N b u r x y, Increasing q p := by
  intro p hp
  simp only [all,mem_union,mem_insert,mem_singleton] at hp
  rcases hp with ((a|a)|a)|(rfl|rfl)
  · exact monotone_grid _ _ _ _ p a
  · exact monotone_grid _ _ _ _ p a
  · exact monotone_grid _ _ _ _ p a
  · exact fun _ _ h hi => lt_of_lt_of_le hi h
  · exact fun _ _ h hi => le_trans hi h

theorem cardinal (N : ℕ) (b r x y : ℝ)
    (h : ∀ i j, q i - q j ≤ 2*R) (hu : 0 < u) (ht : R = (t:ℝ)*u) :
    (all q N b u r x y).card ≤ 3*(2*t+1)+2 := by
  unfold all
  refine (card_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (card_union_le _ _).trans ?_
    have ha := (card_union_le _ _).trans (add_le_add (cardinal_grid N b h hu ht)
      (cardinal_grid N (b-r) h hu ht))
    exact (add_le_add ha (cardinal_grid N (b+r) h hu ht)).trans (by omega)
  · exact (card_insert_le _ _).trans (by rw [card_singleton])

variable {i j : α} (h : Holds (all q N b u r x y) i j)
include h

theorem plain (k : Fin N) : b + k.val*u ≤ q i ↔ b + k.val*u ≤ q j :=
  (h.mono (Subset.trans (subset_union_left (s₂:=grid q N (b-r) u))
    (Subset.trans (subset_union_left (s₂:=grid q N (b+r) u)) (subset_union_left)))).grid k

theorem plus (k : Fin N) : b + k.val*u ≤ q i + r ↔ b + k.val*u ≤ q j + r := by
  have hc : grid q N (b-r) u ⊆ all q N b u r x y := by simp only [all]; grind
  have he := (h.mono hc).grid k
  constructor <;> intro hv
  · linarith only [he.mp (by linarith only [hv])]
  · linarith only [he.mpr (by linarith only [hv])]

theorem minus (k : Fin N) : b + k.val*u ≤ q i - r ↔ b + k.val*u ≤ q j - r := by
  have hc : grid q N (b+r) u ⊆ all q N b u r x y := by simp only [all]; grind
  have he := (h.mono hc).grid k
  constructor <;> intro hv
  · linarith only [he.mp (by linarith only [hv])]
  · linarith only [he.mpr (by linarith only [hv])]

theorem lower : x < q i ↔ x < q j := h (fun i => x < q i) (by simp [all])

theorem upper : y ≤ q i ↔ y ≤ q j := h (fun i => y ≤ q i) (by simp [all])

end
end SFM.Sparse.Cuts
