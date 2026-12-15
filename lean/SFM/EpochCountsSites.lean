module

public import SFM.EpochCountsTraces
public import SFM.InternalPricePositions

/-!
# Position charges for rows chosen before the public word

All ties at a position contribute a single leaf to the sorting tree.
The count can therefore be bounded either by the width of the dirty
rows or by the number of rounded centers over the entire alphabet.
-/

@[expose] public section
namespace SFM.Sparse.Parity
open Finset Repair BaseField FilterPilot
open scoped Classical
noncomputable section

variable {α ι σ : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (D : Slab.Layout α ι σ) {φ : ι → ℝ} {m h : ℕ} {r ζ : ℝ}
    (p : Fin 2)

def rowSites (r : ℝ) (p : Fin 2) (w : Rows m) : ℕ :=
  (Runs.occupied D.q (block D r (number p w))).card

def rowLoad (r : ℝ) (p : Fin 2) (fresh : Rows m → Prop) :=
  ∑ w ∈ univ.filter fresh, rowSites D r p w

theorem rowLoad_total (hr : 0 < r) (fresh : Rows m → Prop) :
    rowLoad D r p fresh ≤ (univ.image D.q).card :=
  (sum_le_sum_of_subset (filter_subset fresh univ)).trans
    (position_count D (isParity m p) hr)

theorem rowSites_width (B : Bands D.q φ m h r ζ) (u : Rows m) :
    rowSites D r p u ≤ 4 * (4*h) := by
  let a := lo r p u - r/4
  have ha : aligned 0 ζ a := by
    refine ⟨(index p u : ℤ) * (4*h) - 4*h - h,?_⟩
    unfold a
    rw [lo,hi,B.period]
    push_cast
    ring
  have ht : Folds.tick a ζ (4*(4*h)) = a + 4*r := by
    rw [Folds.tick,B.period]
    push_cast
    ring
  have hs : Runs.occupied D.q (block D r (number p u)) ⊆
      (range (4*(4*h))).image (Folds.tick a ζ) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := (Runs.mem_occupied D.q).mp hy
    obtain ⟨hl,hu⟩ := bounds (show Region r p u D.q from ⟨i,(mem_block D i).mp hi⟩)
    change a ≤ D.q i at hl
    change D.q i < _ at hu
    obtain ⟨j,hj⟩ := aligned.tick B.tick ha (B.positions i).2 hl
    refine mem_image.mpr ⟨j,mem_range.mpr ((Folds.tick_increasing a B.tick).lt_iff_lt.mp ?_),hj⟩
    rw [hj,ht]
    unfold a
    linarith only [hu,width r p u,B.positive]
  exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)

theorem rowLoad_width (B : Bands D.q φ m h r ζ) (fresh : Rows m → Prop) :
    rowLoad D r p fresh ≤ (univ.filter fresh).card * (4 * (4*h)) := by
  refine (sum_le_sum fun w _ => rowSites_width D p B w).trans ?_
  rw [sum_const,smul_eq_mul]

end
end SFM.Sparse.Parity
