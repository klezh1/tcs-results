module
public import SFM.SparseParity
public import SFM.RepairLattice
import Mathlib.Tactic.Positivity

/-!
# A finite mesh for an entire fold

The integration grid is only a finite accounting device. The actual
strip lists are constructed from the supported labels in each window
and have a separate, much smaller, query bound.
-/

@[expose] public section
namespace SFM.Sparse.Parity
open Finset Widths Folds Repair
noncomputable section

variable {ι : Type*} {q φ : ι → ℝ} {m h k : ℕ} {R ζ δ : ℝ}

def points (m h : ℕ) (R ζ : ℝ) :=
  (range ((2*m+2)*(4*h)+1)).image (tick (-R) ζ)

theorem mesh (m h : ℕ) (R : ℝ) (hζ : 0 < ζ) :
    Mesh (points m h R ζ) (-R) ζ ((2*m+2)*(4*h)) := by
  refine Mesh.of_points hζ (fun i hi =>
    mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi))) ?_
  intro x hx _ _
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact ⟨i,rfl⟩

/-- h is the number of ticks in the displacement radius. -/
structure Bands (q φ : ι → ℝ) (m h : ℕ) (R ζ : ℝ) : Prop where
  tick : 0 < ζ
  positive : 0 < R
  period : R = 4 * (h:ℝ) * ζ
  covers : 1 ≤ (m:ℝ) * R
  positions : ∀ i, (0 ≤ q i ∧ q i ≤ 1) ∧ aligned 0 ζ (q i)
  lattice : ∀ i, aligned 0 ζ (φ i)
  bound : ∀ i, |φ i| ≤ R/4

namespace Bands

variable (B : Bands q φ m h R ζ)
include B

theorem last : Folds.tick (-R) ζ ((2*m+2)*(4*h)) = ((2*m+1:ℕ):ℝ)*R := by
  rw [Folds.tick,B.period]
  push_cast
  ring

theorem limits {y : ℝ} (hy : y ∈ points m h R ζ) :
    -R ≤ y ∧ y ≤ ((2*m+1:ℕ):ℝ)*R := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
  have hinc := (tick_increasing (-R) B.tick).monotone
  exact ⟨by simpa using hinc (Nat.zero_le i),
    (hinc (Nat.le_of_lt_succ (mem_range.mp hi))).trans_eq B.last⟩

theorem cover {y : ℝ} (hy : y ∈ points m h R ζ) (hn : levelGap (points m h R ζ) y ≠ 0) :
    ∃! v : Fin 2 × Fin (m+1), lo R v.1 v.2 < y ∧ y ≤ hi R v.1 v.2 := by
  refine unique_window B.positive ?_ (B.limits hy).2
  by_contra! he
  apply hn
  rw [levelGap]
  apply dite_eq_right
  rintro ⟨x,hx⟩
  exact (mem_filter.mp hx).2.not_ge (he.trans (B.limits (mem_filter.mp hx).1).1)

theorem grid_mem {y : ℝ} (ha : aligned 0 ζ y)
    (hl : -R ≤ y) (hu : y ≤ ((2*m+1:ℕ):ℝ)*R) : y ∈ points m h R ζ := by
  have he : aligned 0 ζ (-R) := by
    refine ⟨-(4*(h:ℤ)),?_⟩
    rw [B.period]
    push_cast
    ring
  obtain ⟨j, rfl⟩ := aligned.tick B.tick he ha hl
  exact (mesh m h R B.tick).points j
    ((tick_increasing _ B.tick).le_iff_le.mp (hu.trans_eq B.last.symm))

theorem in_grid {y : ℝ} (ha : aligned 0 ζ y)
    (hl : -R/4 ≤ y) (hu : y ≤ 1+R/4) : y ∈ points m h R ζ := by
  refine B.grid_mem ha (by linarith only [hl,B.positive]) ?_
  push_cast
  linarith only [hu,B.covers,B.positive]

theorem grid : Folds.Grid (points m h R ζ) q φ := by
  refine ⟨⟨_,(mesh m h R B.tick).points 0 (Nat.zero_le _)⟩,?_,?_⟩
  · intro i
    refine B.in_grid ((B.positions i).2.plus (B.lattice i)) ?_ ?_ <;>
      linarith only [(B.positions i).1,abs_le.mp (B.bound i)]
  · intro i
    refine B.in_grid ((B.positions i).2.minus (B.lattice i)) ?_ ?_ <;>
      linarith only [(B.positions i).1,abs_le.mp (B.bound i)]

theorem fixed : Folds.Grid (points m h R ζ) q (fun _ => R/4) := by
  have h' : Bands q (fun _ => R/4) m h R ζ := by
    refine ⟨B.tick,B.positive,B.period,B.covers,B.positions,?_,?_⟩
    · intro i
      refine ⟨(h:ℤ),?_⟩
      rw [B.period]
      push_cast
      ring
    · exact fun _ => (abs_of_pos (div_pos B.positive (by norm_num : (0:ℝ) < 4))).le
  exact h'.grid

theorem slice (p : Fin 2) (j : Fin (m+1)) :
    Mesh (points m h R ζ) (lo R p j) ζ (4*h) := by
  have hb : index p j * (4*h) + 4*h ≤ (2*m+2)*(4*h) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (index_le p j))
  have ha : Folds.tick (-R) ζ (index p j * (4*h)) = lo R p j := by
    rw [Folds.tick,lo,hi,B.period]
    push_cast
    ring
  exact ha ▸ (mesh m h R B.tick).slice hb

theorem stop (p : Fin 2) (j : Fin (m+1)) :
    Folds.tick (lo R p j) ζ (4*h) = hi R p j := by
  rw [Folds.tick,lo,B.period]
  push_cast
  ring

theorem subdivision (p : Fin 2) (j : Fin (m+1)) (D : Finset ι)
    (hext : ∀ i ∉ D, φ i = R/4)
    (hk : 0 < k) (hδ : 0 ≤ δ) (hacc : 1 ≤ δ * (k:ℝ)) :
    ∃ S, Window (points m h R ζ) q φ (R/4) δ (lo R p j) (hi R p j) S ∧
      S.length ≤ (2 * (localSet D q R p j).card + 2) *
        (4 * k * (Nat.clog 2 (4*h) + 1) + 1) := by
  have hm := B.slice p j
  have hx := hm.points (2*h) (by omega)
  have hd : Folds.tick (lo R p j) ζ (2*h) - lo R p j = R/2 := by
    rw [Folds.tick,B.period]
    push_cast
    ring
  have hb := B.stop p j
  have h1 := width R p j
  have hh := local_partition hm B.grid B.fixed D hext B.bound
    (div_nonneg B.positive.le (by norm_num)) hx
    (by linarith only [hd]) (by linarith only [hd,hb,h1]) hk hδ hacc
  rw [hb] at hh
  exact hh

end Bands
end
end SFM.Sparse.Parity
