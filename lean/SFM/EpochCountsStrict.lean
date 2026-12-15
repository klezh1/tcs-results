module

public import SFM.FiniteMenuDirtyRows
public import SFM.SparseRegion

/-!
# Strict separation for the comparison pilot

The prefix uses the left-closed enlargement. Its left endpoint must
itself be excluded from any untraced segment. The integer window counts
already include endpoints, so this costs no extra rows.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Local
open Finset Repair BaseField
open scoped Classical
noncomputable section

variable {η : Type} (C : Finset η) (a b : η → ℕ)
    {m : ℕ} (p : Fin 2) {h : ℕ} {R ζ : ℝ} {x y : ℕ} {u : Rows m}

theorem clean_strict (hc : u ∉ dirty C a b p h m)
    (hx : segment x y ⊆ C.biUnion fun i => segment (a i) (b i))
    (hz : 0 < ζ) (hr : R = 4 * (h:ℝ) * ζ) :
    ((x:ℝ)*ζ < Windows.lo R (number p u) - R/4 ∧
      (y:ℝ)*ζ < Windows.lo R (number p u) - R/4) ∨
    (Windows.hi R (number p u) + R/4 ≤ (x:ℝ)*ζ ∧
      Windows.hi R (number p u) + R/4 ≤ (y:ℝ)*ζ) := by
  have hm (z : ℕ) (hmem : z ∈ segment x y) : z + 4*h ∈ shifted C a b h := by
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp (hx hmem)
    have he := mem_segment.mp hh
    exact mem_biUnion.mpr ⟨i,hi,mem_segment.mpr (by omega)⟩
  have hl (t : ℕ) (ht : t ∈ segment x y) (he : t + 4*h + h ≤ index p u * (4*h)) :
      (t:ℝ)*ζ < lo R p u - R/4 := by
    have hg : t + 4*h + h < index p u * (4*h) := by
      by_contra! hge
      have hw : t+4*h ∈ (window (4*h) h (index p u)).sites := mem_window.mpr (by omega)
      exact hc (mem_filter.mpr ⟨mem_univ _,not_disjoint_iff.mpr ⟨_,hw,hm _ ht⟩⟩)
    have ht' := mul_lt_mul_of_pos_right (Nat.cast_lt (α:=ℝ) |>.mpr hg) hz
    push_cast at ht'
    rw [lo,hi,hr]
    linarith only [ht']
  have hu (t : ℕ) (ht : index p u * (4*h) + h ≤ t) : hi R p u + R/4 ≤ (t:ℝ)*ζ := by
    have ht' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr ht) hz.le
    push_cast at ht'
    rw [hi,hr]
    linarith only [ht']
  rw [start,stop_eq]
  exact (clean_integer C a b p hc hx).imp
    (fun h => ⟨hl _ (mem_segment.mpr (by omega)) h.1,
      hl _ (mem_segment.mpr (by omega)) h.2⟩) (fun h => ⟨hu _ h.1,hu _ h.2⟩)

end
end SFM.Sparse.Parity.Local
