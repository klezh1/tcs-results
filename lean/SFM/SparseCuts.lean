module
public import SFM.SparseCanonRow
public import SFM.BaseFieldExterior

/-!
# Charging only the live exterior thresholds

On a row of width at most twice the period, at most twice the
subdivision count plus one grid thresholds can change. The argument
uses the least changing index, and does not require a closed grid.
-/

@[expose] public section
namespace SFM.Sparse.Cuts
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {q : α → ℝ} {u R : ℝ} {t : ℕ}

def Increasing (q : α → ℝ) (p : α → Prop) := ∀ i j, q j ≤ q i → p j → p i

def list (q : α → ℝ) (N : ℕ) (b u : ℝ) :=
  (range N).filter fun k : ℕ => (∃ i, q i < b + k*u) ∧ ∃ j, b + k*u ≤ q j

def grid (q : α → ℝ) (N : ℕ) (b u : ℝ) :=
  (list q N b u).image fun (k : ℕ) i => b + k*u ≤ q i

theorem monotone_grid (q : α → ℝ) (N : ℕ) (b u : ℝ) :
    ∀ p ∈ grid q N b u, Increasing q p := by
  intro p hp
  obtain ⟨k,_,rfl⟩ := mem_image.mp hp
  exact fun i j h hh => le_trans hh h

theorem cardinal_grid (N : ℕ) (b : ℝ)
    (h : ∀ i j, q i - q j ≤ 2*R) (hu : 0 < u) (ht : R = (t:ℝ)*u) :
    (grid q N b u).card ≤ 2*t + 1 := by
  refine card_image_le.trans ?_
  let S := list q N b u
  by_cases he : S.Nonempty
  · let k := S.min' he
    have hk : k ∈ S := min'_mem S he
    have hp : S ⊆ Icc k (k+2*t) := by
      intro l hl
      refine mem_Icc.mpr ⟨min'_le _ _ hl,?_⟩
      obtain ⟨i,hi⟩ := (mem_filter.mp hk).2.1
      obtain ⟨j,hj⟩ := (mem_filter.mp hl).2.2
      apply (Nat.cast_le (α := ℝ)).mp
      apply (mul_le_mul_iff_left₀ hu).mp
      push_cast
      have hj' := h j i
      rw [ht] at hj'
      linarith only [hi,hj,hj']
    exact (card_le_card hp).trans (by rw [Nat.card_Icc]; omega)
  · change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _

def Holds (c : Finset (α → Prop)) (i j : α) := ∀ p ∈ c, p i ↔ p j

theorem Holds.mono {c c' : Finset (α → Prop)} {i j : α} (h : Holds c i j)
    (hc : c' ⊆ c) : Holds c' i j := fun p hp => h p (hc hp)

theorem Holds.grid {N : ℕ} {b : ℝ} {i j : α} (h : Holds (grid q N b u) i j)
    (k : Fin N) : b + k.val*u ≤ q i ↔ b + k.val*u ≤ q j := by
  by_cases hv : k.val ∈ list q N b u
  · exact h _ (mem_image_of_mem _ hv)
  constructor
  · intro hi
    exact le_of_not_gt fun hj => hv (mem_filter.mpr ⟨mem_range.mpr k.isLt,⟨j,hj⟩,i,hi⟩)
  · intro hj
    exact le_of_not_gt fun hi => hv (mem_filter.mpr ⟨mem_range.mpr k.isLt,⟨i,hi⟩,j,hj⟩)

end
end SFM.Sparse.Cuts
