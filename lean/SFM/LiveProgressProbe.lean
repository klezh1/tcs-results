module

public import SFM.LiveProgressPlacement
public import SFM.LiveProgressGrid
import Mathlib.Algebra.BigOperators.Field

/-!
# A recorded cell experiment using the common activation catalog

The sampled atom pair has a finite set of possible reports. The reporting
law can append arbitrary fields, depending even on the table and the two
tapes. Decoding must recover the chosen cell. The construction proves
that every compatible input gives that cell positive exchange mass and
that its projection has the four-corner sampler's exact law.
-/

@[expose] public section
namespace SFM.LiveProgress

open Finset Interleave SampleGrid PressureAssembly Slab SlabSlack
open scoped Classical
noncomputable section

variable {α ι σ β Ω I W γ δ Y : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}

namespace Frame.Windows

variable {A : Frame D r t Ω} {B : A.Windows W} {h : A.Positive}
  [Fintype W] [DecidableEq W] {J : I → Type*} {S : ∀ i, A.Setting (J i)}
  {L : Side α ι W γ} {R : Side α ι W δ}
  {N : ℕ} {g : ℝ} [Fintype Y]

/-- One distribution of extra report fields for each possible sampled
pair. Unused outputs have zero mass. -/
structure Recording (B : A.Windows W) (h : A.Positive) (S : ∀ i, A.Setting (J i))
    (L : Side α ι W γ) (R : Side α ι W δ) (Y : Type*) [Fintype Y] (N : ℕ) (g : ℝ) where
  left : ∀ u, B.Orientation S (R.atoms u) L N g
  right : ∀ z, B.Orientation S (L.atoms z) R N g
  distinctL : ∀ z k, (L.atoms z k).Nodup
  distinctR : ∀ u k, (R.atoms u k).Nodup
  volume : ∀ o, 0 < (B.tables h).volume o
  cellAt : Y → Cell α ι W
  separate : ∀ y, Disjoint (D.A (cellAt y).left) (D.A (cellAt y).right)
  data : L.Draw → R.Draw → ↥A.ν.support → W → ι → ι → Y → ℝ
  nn : ∀ z u o k i j y, 0 ≤ data z u o k i j y
  full : ∀ z u o k, ∀ i ∈ (L.atoms z k).toFinset, ∀ j ∈ (R.atoms u k).toFinset,
    ∑ y, data z u o k i j y = 1
  decode : ∀ z u o k, ∀ i ∈ (L.atoms z k).toFinset, ∀ j ∈ (R.atoms u k).toFinset,
    ∀ y, data z u o k i j y ≠ 0 →
      cellAt y = tagged D.A k (B.pre k) (L.atoms z k) (R.atoms u k) i j

namespace Recording
variable (P : B.Recording h S L R Y N g)

def chance (z : L.Draw) (u : R.Draw) (o : ↥A.ν.support) (y : Y) :=
  (∑ k, (B.tables h).q k o *
    ∑ i ∈ (L.atoms z k).toFinset, ∑ j ∈ (R.atoms u k).toFinset,
      weight D.A (A.V o).f (B.pre k) (L.atoms z k) (R.atoms u k) i j *
        P.data z u o k i j y) / (B.tables h).volume o

theorem chance_nn (z : L.Draw) (u : R.Draw) (o : ↥A.ν.support) (y : Y) :
    0 ≤ P.chance z u o y := by
  refine div_nonneg (sum_nonneg fun k _ => mul_nonneg ((B.tables h).nonneg k o)
    (sum_nonneg fun i hi => sum_nonneg fun j hj => mul_nonneg ?_ (P.nn z u o k i j y)))
    (P.volume o).le
  exact weight_nn D.A (A.V o).submodular _ ((P.left u).separate k z) hi hj

theorem decoded (z : L.Draw) (u : R.Draw) (o : ↥A.ν.support) (k : W)
    {i j : ι} (hi : i ∈ (L.atoms z k).toFinset) (hj : j ∈ (R.atoms u k).toFinset)
    (f : Cell α ι W → ℝ) :
    ∑ y, P.data z u o k i j y * f (P.cellAt y) =
      f (tagged D.A k (B.pre k) (L.atoms z k) (R.atoms u k) i j) := by
  let c := tagged D.A k (B.pre k) (L.atoms z k) (R.atoms u k) i j
  calc
    _ = ∑ y, P.data z u o k i j y * f c := by
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : P.data z u o k i j y = 0
      · rw [hy, zero_mul, zero_mul]
      rw [P.decode z u o k i hi j hj y hy]
    _ = _ := by rw [← sum_mul, P.full z u o k i hi j hj, one_mul]

theorem projection (z : L.Draw) (u : R.Draw) (o : ↥A.ν.support)
    (f : Cell α ι W → ℝ) :
    ∑ y, P.chance z u o y * f (P.cellAt y) =
      (∑ k, (B.tables h).q k o *
        ∑ i ∈ (L.atoms z k).toFinset, ∑ j ∈ (R.atoms u k).toFinset,
          weight D.A (A.V o).f (B.pre k) (L.atoms z k) (R.atoms u k) i j *
          f (tagged D.A k (B.pre k) (L.atoms z k) (R.atoms u k) i j)) /
        (B.tables h).volume o := by
  simp only [chance, div_mul_eq_mul_div, ← sum_div]
  congr 1
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum, P.decoded z u o k hi hj]

include P in
theorem measured (z : L.Draw) (u : R.Draw) (o : ↥A.ν.support) (k : W) :
    (B.tables h).H k o = (B.tables h).q k o *
      Interleave.mass (A.V o).f (B.pre k) (cover D.A (L.atoms z k)) (cover D.A (R.atoms u k)) := by
  change B.prob k * B.mass k o / A.θ o = (B.prob k / A.θ o) * _
  rw [(P.left u).measured k o o.property z, div_mul_eq_mul_div]

theorem total (z : L.Draw) (u : R.Draw) (o : ↥A.ν.support) :
    ∑ y, P.chance z u o y = 1 := by
  have ht := P.projection z u o (fun _ => 1)
  simp only [mul_one] at ht
  rw [ht, div_eq_iff (P.volume o).ne', one_mul, Tables.volume]
  refine sum_congr rfl fun k _ => ?_
  rw [P.measured z u o k, weight_total _ _ _ (P.distinctL z k) (P.distinctR u k)]

def law : Channel (↥A.ν.support) L.Draw R.Draw Y where
  prior o := A.ν.prob o
  nonneg o := A.ν.nonneg _ o.property
  total := by simpa only [sum_coe_sort] using A.ν.mass
  chance := P.chance
  valid := P.chance_nn
  full := P.total

theorem recorded (z : L.Draw) (u : R.Draw) (o : ↥A.ν.support)
    (f : Cell α ι W → ℝ) :
    ∑ y, P.law.chance z u o y * f (P.cellAt y) =
      ∑ k, ((B.tables h).H k o / (B.tables h).volume o) *
        Program.mean (A.V o).f (readCell k D.A (B.pre k) (L.atoms z k) (R.atoms u k) f)
          (sample D.A (B.pre k) (L.atoms z k) (R.atoms u k)) := by
  change ∑ y, P.chance z u o y * f (P.cellAt y) = _
  rw [P.projection, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [P.measured z u o k, div_mul_eq_mul_div, mul_assoc,
    cells_law _ (A.V o).submodular _ _ (P.distinctL z k) (P.distinctR u k)
      ((P.left u).separate k z)]

variable [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

theorem positive {y : Y} {o : ↥A.ν.support} (ho : o ∈ P.law.possible y) :
    0 < cell D.A (A.V o).f (P.cellAt y).pre (P.cellAt y).left (P.cellAt y).right := by
  have hjo := (mem_filter.mp ho).2
  have hpr : (∑ z, ∑ u, P.chance z u o y) ≠ 0 := (mul_ne_zero_iff.mp hjo.ne').2
  obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero hpr
  obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero hz
  unfold chance at hu
  obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.mp hu).1
  obtain ⟨i, hi, he⟩ := exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hk).2
  obtain ⟨j, hj, hf⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨hw, hd⟩ := mul_ne_zero_iff.mp hf
  rw [P.decode z u o k i hi j hj y hd]
  exact (weight_nn D.A (A.V o).submodular _ ((P.left u).separate k z) hi hj).lt_of_ne hw.symm

variable [Fintype I] (s : Budget.Scale)

def probe : Probe (B.tables h) L R Y N g (A.maximum s S) where
  law := P.law
  cellAt := P.cellAt
  leftSettings := fun u =>
    Classical.choice (B.orientation_settings h S _ s L N g (P.left u))
  rightSettings := fun z =>
    Classical.choice (B.orientation_settings h S _ s R N g (P.right z))
  leftDistinct := P.distinctL
  rightDistinct := P.distinctR
  volume_pos := P.volume
  disjoint := P.separate
  positive := fun _ _ _ ho => P.positive ho
  recorded := P.recorded

end Recording
end Frame.Windows
end
end SFM.LiveProgress
