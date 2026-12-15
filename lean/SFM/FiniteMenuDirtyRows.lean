module

public import SFM.FiniteMenuRow
public import SFM.RepairWindows

/-!
# Affected sparse rows in mesh units

The index of the row is the right, not the left, endpoint divided
by its width. Shift the trace by one width before applying the integer
window bound. Thus the first window and stationary ties are included.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Local
open Finset Repair
open scoped Classical
noncomputable section

variable {η : Type} (C : Finset η) (a b : η → ℕ)
    {m D : ℕ} (p : Fin 2) {h : ℕ}

def shifted (h : ℕ) :=
  C.biUnion fun i => segment (a i + 4*h) (b i + 4*h)

def dirty (h m : ℕ) :=
  univ.filter fun u : Rows m =>
    ¬ Disjoint (window (4*h) h (index p u)).sites (shifted C a b h)

theorem dirty_count (hh : 0 < h) (hd : ∀ i ∈ C, displacement (a i) (b i) ≤ D) :
    (dirty C a b p h m).card * (4*h) ≤ C.card * (D + 5*(4*h)) := by
  let J := (univ : Finset (Rows m)).image (index p)
  have hm : (dirty C a b p h m).card ≤ (affected J (4*h) h (shifted C a b h)).card := by
    refine card_le_card_of_injOn (index p) ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),(mem_filter.mp hi).2⟩
    · intro i _ j _ he
      apply Fin.ext
      unfold index at he
      omega
  refine (Nat.mul_le_mul_right _ hm).trans
    (width_cover_le J (h := 4*h) (r := h) (by omega) (by omega) C
      (fun i => a i + 4*h) (fun i => b i + 4*h) ?_)
  intro i hi
  have hi' := hd i hi
  unfold displacement at hi' ⊢
  omega

variable {R ζ : ℝ} {x y : ℕ} {u : Rows m}

theorem clean_integer (hc : u ∉ dirty C a b p h m)
    (hx : segment x y ⊆ C.biUnion fun i => segment (a i) (b i)) :
    (x + 4*h + h ≤ index p u * (4*h) ∧ y + 4*h + h ≤ index p u * (4*h)) ∨
    (index p u * (4*h) + h ≤ x ∧ index p u * (4*h) + h ≤ y) := by
  have hm : ∀ z ∈ segment x y, z + 4*h ∈ shifted C a b h := by
    intro z hz
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp (hx hz)
    exact mem_biUnion.mpr ⟨i,hi,mem_segment.mpr (by
      have h' := mem_segment.mp hh
      omega)⟩
  by_contra hn
  let t := max (min x y) (index p u * (4*h) - (4*h + h))
  have ht : t ∈ segment x y := mem_segment.mpr (by unfold t; omega)
  have hw : t+4*h ∈ (window (4*h) h (index p u)).sites :=
    mem_window.mpr (by unfold t; omega)
  exact hc (mem_filter.mpr ⟨mem_univ _,not_disjoint_iff.mpr ⟨_,hw,hm _ ht⟩⟩)

theorem clean_real (hc : u ∉ dirty C a b p h m)
    (hx : segment x y ⊆ C.biUnion fun i => segment (a i) (b i))
    (hz : 0 < ζ) (hr : R = 4 * (h:ℝ) * ζ) :
    ((x:ℝ)*ζ + R/4 ≤ lo R p u ∧ (y:ℝ)*ζ + R/4 ≤ lo R p u) ∨
    (hi R p u ≤ (x:ℝ)*ζ - R/4 ∧ hi R p u ≤ (y:ℝ)*ζ - R/4) := by
  have hl (t : ℕ) (ht : t + 4*h + h ≤ index p u * (4*h)) : (t:ℝ)*ζ + R/4 ≤ lo R p u := by
    have ht' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ht) hz.le
    push_cast at ht'
    rw [lo,hi,hr]
    linarith only [ht']
  have hu (t : ℕ) (ht : index p u * (4*h) + h ≤ t) : hi R p u ≤ (t:ℝ)*ζ - R/4 := by
    have ht' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ht) hz.le
    push_cast at ht'
    rw [hi,hr]
    linarith only [ht']
  exact (clean_integer C a b p hc hx).imp (fun h => ⟨hl _ h.1,hl _ h.2⟩)
    (fun h => ⟨hu _ h.1,hu _ h.2⟩)

end
end SFM.Sparse.Parity.Local
