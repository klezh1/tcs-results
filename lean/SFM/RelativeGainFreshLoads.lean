module

public import SFM.InternalPricePatchPool

/-!
# Pricing sparse patches by active positions

The active positions are the live atoms in the installed support of a
single slot. Their enlarged windows are disjoint at fixed parity.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (patch : R.FreshRows)

theorem patchLoads_of_bound {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ j i w, patch j i w → (R.rowSupport P j i w).Nonempty)
    (h : ∀ j i w, patch j i w → (((H.G.outside j.1)ᶜ.card:ℝ) ≤ C)) :
    R.PatchLoads P patch C := by
  refine ⟨ha, ?_⟩
  intro j i
  by_cases he : ∃ w, patch j i w
  · obtain ⟨w, hw⟩ := he
    exact le_trans (Nat.cast_le.mpr ((Sparse.Parity.total (R.sparseBands P j i).positive i.2 _).trans
      (Sparse.activeSet_size _ _))) (h j i w hw)
  · have ht : univ.filter (patch j i) = ∅ :=
      eq_empty_of_forall_notMem fun w hw => he ⟨w,(mem_filter.mp hw).2⟩
    rwa [ht,sum_empty,Nat.cast_zero]

end
end SFM.LiveProgress.Reset.Design

