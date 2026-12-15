module

public import SFM.BaseFieldOmit
public import SFM.BaseFieldTrial
import Mathlib.Tactic.Positivity

/-!
# Pointwise estimates for the public primary split

An accepted trial specifies its mesh endpoint and the exponent cap in
the sign comparisons. The cap suffices whenever the endpoint's cell is
long enough, regardless of the other profile values. The omitted cells
are certified using only their endpoints and the public slab positions.
-/

@[expose] public section
namespace SFM.BaseField.Windows
open Finset Widths Folds Slab SlabSlack
noncomputable section

variable {α ι σ β : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {s : Budget.Scale} {t : Scale ι}
  {N n : ℕ} {ζ h p H : ℝ} {R : Finset ℝ} {j : ℤ}
  {q φ : ι → ℝ} {f : Finset ι → ℝ}

theorem profile_nn (hf : IsSubmodular f) (q φ : ι → ℝ) (R : Finset ℝ) (l u : ℝ) :
    0 ≤ sweep R l u (profile f q φ) :=
  sum_nonneg fun _ _ => mul_nonneg (levelGap_nonneg _ _) (gap_nonneg hf _ _)

def Chosen (R : Finset ℝ) (q φ : ι → ℝ) (j : ℤ) (h p H : ℝ)
    (f : Finset ι → ℝ) : Prop :=
  let b := sweep R (lo h j) (hi h j) (profile f q φ)
  ∃ y ∈ R, lo h j < y ∧ y ≤ hi h j ∧ H = profile f q φ y ∧
    b ≤ 2*h*H ∧ ∃ d : ℕ, 2*h ≤ 2^d * levelGap R y ∧ p = activation d b (2*h*H)

theorem Chosen.rounded (hf : IsSubmodular f) (hc : Chosen R q φ j h p H f) :
    let b := sweep R (lo h j) (hi h j) (profile f q φ)
    b / 2 ≤ 2 * h * p * H ∧ 2 * h * p * H ≤ b := by
  obtain ⟨y,hy,hl,hu,rfl,ha,d,hd,rfl⟩ := hc
  have hb := profile_nn hf q φ R (lo h j) (hi h j)
  have hw : levelGap R y * profile f q φ y ≤
      sweep R (lo h j) (hi h j) (profile f q φ) :=
    single_le_sum (fun x _ => mul_nonneg (levelGap_nonneg R x) (gap_nonneg hf _ _))
      (mem_filter.mpr ⟨hy,hl,hu⟩)
  have hu' : 2 * h * profile f q φ y ≤
      2 ^ d * sweep R (lo h j) (hi h j) (profile f q φ) := by
    refine (mul_le_mul_of_nonneg_right hd (gap_nonneg hf _ _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  obtain ⟨h₁,h₂⟩ := activation_bounds hb ha hu'
  rw [← mul_assoc, mul_comm _ (2 * h)] at h₁ h₂
  exact ⟨h₁,h₂⟩

variable [Fintype σ]

def Short (D : Layout α ι σ) (x : σ → ℝ) (h₀ δ : ℝ)
    (R : Finset ℝ) (j : ℤ) (h : ℝ) : Prop :=
  h ≤ h₀ ∧ lo h j ∈ R ∧ hi h j ∈ R ∧ ∃ z,
    inside h j (x z) ∧ Isolated D.q (Competitor.preceding D z)
      (Competitor.including D z) (x z) δ

def piece (q : ι → ℝ) (G : Grids N n) (f : Finset ι → ℝ)
    (angles : Direction N n → ι → ℝ) (x : Index ζ G) :=
  sweep (grid G x.1) (lo (height ζ x.1) x.2) (hi (height ζ x.1) x.2)
    (profile f q (angles x.1))

theorem short_bound (V : Visit D r) (hz : 0 < ζ)
    (angles : Direction N n → ι → ℝ) (hφ : ∀ d i, |angles d i| ≤ height ζ d / 4)
    (G : Grids N n) {W : Type*} [Fintype W]
    (w : W → Index ζ G) (hw : Function.Injective w) (x : σ → ℝ)
    {h₀ δ : ℝ} (h₀n : 0 ≤ h₀) (hs : 2 * h₀ ≤ δ) (hsl : h₀ ≤ s.p (-320) * t.w)
    (hc : ∀ k, 0 < piece D.q G (Competitor.table D.A V.f) angles (w k) →
      Short D x h₀ δ (grid G (w k).1) (w k).2 (height ζ (w k).1)) :
    (∑ k, piece D.q G (Competitor.table D.A V.f) angles (w k)) ≤
      2 * (Fintype.card (Direction N n) : ℝ) * s.p (-320) * slabBudget t V := by
  have hf := Competitor.table_submodular D.A V.submodular
    (Competitor.partition_of_perm D (.refl _)).separate
  refine le_trans (omitted_sum hz w hw x V.L V.width_nonneg h₀n
    (fun k => piece D.q G (Competitor.table D.A V.f) angles (w k))
    (fun k => profile_nn hf _ _ _ _ _) ?_) ?_
  · intro k hk
    obtain ⟨hh,hl,hu,z,hi',his⟩ := hc k hk
    exact ⟨z, hi', (slab_sweep V z his (by linarith only [hs,hh]) hi' hl hu
      (hφ (w k).1)).trans (mul_le_mul_of_nonneg_right hh (V.width_nonneg z))⟩
  · rw [slabBudget, ← mul_assoc, mul_assoc (2 * _) (s.p _) t.w]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsl (by positivity))
      (sum_nonneg fun z _ => V.width_nonneg z)

end
end SFM.BaseField.Windows
