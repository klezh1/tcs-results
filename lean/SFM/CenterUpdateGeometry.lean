module

public import SFM.Layers
public import Mathlib.Algebra.Order.Group.MinMax

/-!
# The individual metric at a reset

The base length and all nominal supports are frozen. Every trial position
vector supplies a new direct length and a depth to the exterior of each
support. The maximum includes the base even if the support list is empty.
All extrema below are attained on finite sets.
-/

@[expose] public section

namespace SFM.CenterUpdate

open Finset Layers

noncomputable section

variable {α ι : Type*}

/-- Distances from the two endpoints, scaled as in the balancing cap. -/
def radius (x : ℝ) := min x (1 - x) / 16

theorem radius_nonneg {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) : 0 ≤ radius x :=
  div_nonneg (le_min hx.1 (sub_nonneg.mpr hx.2)) (by norm_num)

theorem radius_lip (x y : ℝ) : |radius x - radius y| ≤ |x - y| / 16 := by
  unfold radius
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  refine div_le_div_of_nonneg_right ((abs_min_sub_min_le_max _ _ _ _).trans ?_) (by norm_num)
  rw [show 1 - x - (1 - y) = y - x by ring, abs_sub_comm y x, max_self]

theorem abs_inf_sub_inf {A : Finset α} (ha : A.Nonempty)
    (f g : α → ℝ) {t : ℝ} (h : ∀ a ∈ A, |f a - g a| ≤ t) :
    |A.inf' ha f - A.inf' ha g| ≤ t := by
  obtain ⟨i, hi, he⟩ := exists_mem_eq_inf' ha f
  obtain ⟨j, hj, he'⟩ := exists_mem_eq_inf' ha g
  exact abs_sub_le_iff.mpr ⟨by linarith only [he', inf'_le f hj, (abs_sub_le_iff.mp (h j hj)).1],
    by linarith only [he, inf'_le g hi, (abs_sub_le_iff.mp (h i hi)).2]⟩

theorem abs_sup_sub_sup {A : Finset α} (ha : A.Nonempty)
    (f g : α → ℝ) {t : ℝ} (h : ∀ a ∈ A, |f a - g a| ≤ t) :
    |A.sup' ha f - A.sup' ha g| ≤ t := by
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup' ha f
  obtain ⟨j, hj, he'⟩ := exists_mem_eq_sup' ha g
  exact abs_sub_le_iff.mpr ⟨by linarith only [he, le_sup' g hi, (abs_sub_le_iff.mp (h i hi)).1],
    by linarith only [he', le_sup' f hj, (abs_sub_le_iff.mp (h j hj)).2]⟩

/-- Cap by the two distances to the same auxiliary vertex. -/
def shortcut (D : α → α → ℝ) (h : α → ℝ) (i j : α) := min (D i j) (h i + h j)

theorem shortcut_pseudo {D : α → α → ℝ} {h : α → ℝ} (hd : IsPseudometric D)
    (hn : ∀ i, 0 ≤ h i) (hl : ∀ i j, h i ≤ D i j + h j) :
    IsPseudometric (shortcut D h) := by
  constructor
  · intro i
    exact (min_eq_left (by rw [hd.self]; exact add_nonneg (hn i) (hn i))).trans (hd.self i)
  · intro i j
    unfold shortcut
    rw [hd.symm i j, add_comm]
  · intro i j k
    have h₁ := min_le_left (D i k) (h i + h k)
    have h₂ := min_le_right (D i k) (h i + h k)
    unfold shortcut
    rcases min_choice (D i j) (h i + h j) with he | he <;>
      rcases min_choice (D j k) (h j + h k) with he' | he' <;> rw [he, he']
    · exact h₁.trans (hd.triangle i j k)
    · linarith only [h₂, hl i j]
    · linarith only [h₂, hl k j, hd.symm k j]
    · linarith only [h₂, hn j]

/-- A direct edge before any shortening. -/
def edge (D : α → α → ℝ) (x : α → ℝ) (i j : α) := D i j + |x i - x j| / 16

theorem edge_pseudo {D : α → α → ℝ} (hd : IsPseudometric D) (x : α → ℝ) :
    IsPseudometric (edge D x) where
  self i := by simp [edge, hd.self]
  symm i j := by rw [edge, edge, hd.symm i j, abs_sub_comm]
  triangle i j k := by
    unfold edge
    linarith only [hd.triangle i j k, abs_sub_le (x i) (x j) (x k)]

theorem edge_lip (D : α → α → ℝ) {x y : α → ℝ} {t : ℝ}
    (hx : ∀ i, |x i - y i| ≤ t) (i j : α) :
    |edge D x i j - edge D y i j| ≤ t / 8 := by
  unfold edge
  rw [add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  have h := abs_abs_sub_abs_le_abs_sub (x i - x j) (y i - y j)
  rw [show x i - x j - (y i - y j) = x i - y i - (x j - y j) by ring] at h
  linarith only [h.trans (abs_sub _ _), hx i, hx j]

/-- Frozen raw distances, base and indexed supports.
Both constant bits are valid exterior competitors. -/
structure Geometry (α ι : Type*) where
  base : α → α → ℝ
  raw : α → α → ℝ
  base_pseudo : IsPseudometric base
  raw_pseudo : IsPseudometric raw
  factor : ι → ℝ
  factor_nonneg : ∀ k, 0 ≤ factor k
  outside : ι → Finset α
  available : ∀ k, (outside k).Nonempty

namespace Geometry

variable (G : Geometry α ι)

def scaled (k : ι) (i j : α) := G.factor k * G.raw i j

theorem scaled_pseudo (k : ι) : IsPseudometric (G.scaled k) where
  self i := by simp [scaled, G.raw_pseudo.self]
  symm i j := by rw [scaled, scaled, G.raw_pseudo.symm]
  triangle i j l := by
    unfold scaled
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (G.raw_pseudo.triangle _ _ _) (G.factor_nonneg _)

def depth (x : α → ℝ) (k : ι) (i : α) :=
  (G.outside k).inf' (G.available k) (edge (G.scaled k) x i)

theorem depth_le (x : α → ℝ) (k : ι) (i : α) {j : α} (hj : j ∈ G.outside k) :
    G.depth x k i ≤ edge (G.scaled k) x i j :=
  inf'_le _ hj

theorem depth_nonneg (x : α → ℝ) (k : ι) (i : α) : 0 ≤ G.depth x k i :=
  le_inf' _ _ fun j _ => (edge_pseudo (G.scaled_pseudo k) x).nonneg i j

theorem depth_zero (x : α → ℝ) (k : ι) {i : α} (hi : i ∈ G.outside k) :
    G.depth x k i = 0 :=
  le_antisymm ((G.depth_le x k i hi).trans_eq ((edge_pseudo (G.scaled_pseudo k) x).self i))
    (G.depth_nonneg x k i)

theorem depth_triangle (x : α → ℝ) (k : ι) (i j : α) :
    G.depth x k i ≤ edge (G.scaled k) x i j + G.depth x k j := by
  obtain ⟨u, hu, he⟩ := exists_mem_eq_inf' (G.available k) (edge (G.scaled k) x j)
  unfold depth
  rw [he]
  exact (G.depth_le x k i hu).trans ((edge_pseudo (G.scaled_pseudo k) x).triangle i j u)

def piece (x : α → ℝ) (i j : α) : Option ι → ℝ
  | none => edge G.base x i j
  | some k => shortcut (edge (G.scaled k) x) (G.depth x k) i j

theorem piece_pseudo (x : α → ℝ) (k : Option ι) :
    IsPseudometric (fun i j => G.piece x i j k) := by
  cases k with
  | none => exact edge_pseudo G.base_pseudo x
  | some k =>
    exact shortcut_pseudo (edge_pseudo (G.scaled_pseudo k) x)
      (G.depth_nonneg x k) (G.depth_triangle x k)

theorem piece_lip {x y : α → ℝ} {t : ℝ} (hx : ∀ i, |x i - y i| ≤ t)
    (i j : α) (k : Option ι) : |G.piece x i j k - G.piece y i j k| ≤ t / 4 := by
  have ht : 0 ≤ t := (abs_nonneg _).trans (hx i)
  cases k with
  | none =>
    exact (edge_lip _ hx i j).trans (by linarith only [ht])
  | some k =>
    have hdepth (a : α) : |G.depth x k a - G.depth y k a| ≤ t / 8 :=
      abs_inf_sub_inf (G.available k) (edge (G.scaled k) x a) (edge (G.scaled k) y a)
        fun b _ => edge_lip _ hx a b
    simp only [piece, shortcut]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le
      ((edge_lip _ hx i j).trans (by linarith only [ht])) ?_)
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith only [hdepth i, hdepth j])

variable [Fintype ι]

def metric (x : α → ℝ) (i j : α) :=
  univ.sup' univ_nonempty (G.piece x i j)

theorem piece_le (x : α → ℝ) (i j : α) (k : Option ι) :
    G.piece x i j k ≤ G.metric x i j := le_sup' (G.piece x i j) (mem_univ k)

theorem base_le (x : α → ℝ) (i j : α) : edge G.base x i j ≤ G.metric x i j :=
  G.piece_le x i j none

theorem gap_le (x : α → ℝ) (i j : α) : |x i - x j| / 16 ≤ G.metric x i j :=
  (le_add_of_nonneg_left (G.base_pseudo.nonneg i j)).trans (G.base_le x i j)

theorem pseudo (x : α → ℝ) : IsPseudometric (G.metric x) where
  self i := by
    obtain ⟨k, _, hk⟩ := exists_mem_eq_sup' univ_nonempty (G.piece x i i)
    exact hk.trans ((G.piece_pseudo x k).self i)
  symm i j := by
    unfold metric
    have he : G.piece x i j = G.piece x j i := funext (fun k => (G.piece_pseudo x k).symm i j)
    rw [he]
  triangle i j l := by
    exact sup'_le _ _ fun k _ => ((G.piece_pseudo x k).triangle i j l).trans
      (add_le_add (G.piece_le x i j k) (G.piece_le x j l k))

theorem metric_lip {x y : α → ℝ} {t : ℝ} (hx : ∀ i, |x i - y i| ≤ t)
    (i j : α) : |G.metric x i j - G.metric y i j| ≤ t / 4 :=
  abs_sup_sub_sup univ_nonempty _ _ (fun k _ => G.piece_lip hx i j k)

theorem radius_triangle (x : α → ℝ) (i j : α) :
    radius (x i) ≤ G.metric x i j + radius (x j) :=
  sub_le_iff_le_add.mp ((le_abs_self _).trans ((radius_lip _ _).trans (G.gap_le x i j)))

def capped (x : α → ℝ) := shortcut (G.metric x) (fun i => radius (x i))

theorem capped_pseudo {x : α → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    IsPseudometric (G.capped x) :=
  shortcut_pseudo (G.pseudo x) (fun i => radius_nonneg (hx i)) (G.radius_triangle x)

theorem capped_lip {x y : α → ℝ} {t : ℝ} (hx : ∀ i, |x i - y i| ≤ t)
    (i j : α) : |G.capped x i j - G.capped y i j| ≤ t / 4 := by
  have h (a : α) := (radius_lip _ _).trans
    (div_le_div_of_nonneg_right (hx a) (by norm_num : (0 : ℝ) ≤ 16))
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (G.metric_lip hx _ _) ?_)
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith only [h i, h j, abs_nonneg (radius (x i) - radius (y i))])

/-- Two conditionally identical labels with the same frozen coefficients
have distance exactly their scalar gap divided by sixteen. -/
theorem metric_zero_pair (x : α → ℝ) {i j : α}
    (hbase : G.base i j = 0) (hraw : G.raw i j = 0) :
    G.metric x i j = |x i - x j| / 16 := by
  refine le_antisymm (sup'_le _ _ ?_) (G.gap_le x i j)
  rintro (_|k) _
  · simp [piece, edge, hbase]
  · refine (min_le_left _ _).trans ?_
    simp [edge, scaled, hraw]

end Geometry
end
end SFM.CenterUpdate
