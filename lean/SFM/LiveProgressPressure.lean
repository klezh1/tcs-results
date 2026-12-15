module

public import SFM.LiveProgressVolume

/-!
# Primary and sparse pressure on the same maximum

Each experiment has its own tapes, grouping and report fields. The catalog
of placements, the launch distances and the scale are shared. A test is
required only in the positive-volume case certified by the reading grid.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab PressureAssembly PermutationClock
noncomputable section

variable {α ι σ β Ω I W E : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}

namespace Frame.Windows
variable {A : Frame D r t Ω} (B : A.Windows W)
  [Fintype I] [Fintype W] [DecidableEq W] {J : I → Type*}
  (s : Budget.Scale) (T : Tests E) (h : A.Positive) (S : ∀ i, A.Setting (J i))

inductive PrimaryTrial (height coef : ℝ) : Prop
  | sample {γ δ Y : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
      [Fintype Y] {L : Side α ι W γ} {R : Side α ι W δ} {N : ℕ} {g : ℝ}
      (P : B.Recording h S L R Y N g)
      (a : P.Launch s T)
      (U V K sep cap err : ℝ)
      (atoms : 0 < N) (groups : 1 ≤ g) (enlarge : 1 ≤ K)
      (scale : 0 ≤ height) (positive : 0 < sep) (radius : 0 ≤ cap) (small : 0 ≤ err)
      (mode : BaseField.Mode (P.probe s) D.leader A.distance K sep cap err)
      (count : g ≤ U * s.p 64) (cost : height * K ≤ V * s.p (-192) * sep)
      (budget : 256 * groupFactor N 1 * U * V ≤ coef)

inductive SparseTrial (height coef : ℝ) : Prop
  | sample {γ δ Y : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
      [Fintype Y] {L : Side α ι W γ} {R : Side α ι W δ} {N : ℕ} {g : ℝ}
      (P : B.Recording h S L R Y N g)
      (a : P.Launch s T)
      (C q sep cap err : ℝ)
      (atoms : 0 < N) (groups : 0 ≤ g) (coef_nn : 0 ≤ C)
      (coef_pos : 0 < q) (coef_le : q ≤ 8)
      (positive : 0 < sep) (radius : 0 ≤ cap) (small : 0 ≤ err)
      (contact : height ≤ C * q * sep)
      (sizes : ∀ i, q ^ 2 * ((L.size i + 1 : ℕ) : ℝ) ≤ s.p (-16))
      (single : ∀ y ∈ P.law.live, (P.probe s).OneCase D.leader A.distance err y)
      (separation : ∀ y ∈ P.law.live,
        sep ≤ A.distance (D.leader (P.cellAt y).left) (D.leader (P.cellAt y).right))
      (close : ∀ y ∈ P.law.live,
        A.distance (D.leader (P.cellAt y).left) (L.point (P.cellAt y).left) ≤ cap)
      (range : 8 * (2 / (N : ℝ) ^ 89 + 2 * (4 * err + 2 * cap)) ≤ sep)
      (budget : Sparse.weight N C g ≤ coef)

structure PrimaryTest (height coef : ℝ) : Prop where
  grid : B.Grid s
  nonneg : 0 ≤ coef
  trial : (∀ o, 0 < (B.tables h).volume o) → B.PrimaryTrial s T h S height coef

structure SparseTest (height coef : ℝ) : Prop where
  grid : B.Grid s
  nonneg : 0 ≤ coef
  trial : (∀ o, 0 < (B.tables h).volume o) → B.SparseTrial s T h S height coef

variable {B s T h S} {height coef : ℝ}

theorem PrimaryTest.bound (Q : B.PrimaryTest s T h S height coef) (hq : T.quiet s) :
    A.ν.nav A.θ (B.charge height) ≤ coef * s.p (-128) * A.maximum s S := by
  have hΛ := (A.maximum_pos s S).le
  rcases Q.grid.dichotomy h with hz | hp
  · rw [B.zero_nav hz]
    exact mul_nonneg (mul_nonneg Q.nonneg (s.nn _)) hΛ
  cases Q.trial hp with
  | sample P a U V K sep cap err atoms groups enlarge scale positive radius small mode
      count cost budget =>
    obtain ⟨_, hr, hm⟩ := P.relative a hq
    have hprec := (s.mono (show (-6400000000 : ℤ) ≤ -640000000 by decide)).trans
      (A.floor_le s S)
    apply le_trans (BaseField.primary_pressure (ν := A.ν) s (P.probe s) height B.prob
      B.mass A.θ (fun _ => rfl) (fun _ _ => rfl) atoms groups hΛ enlarge scale positive
      radius small (s.nn _) hprec (Q.grid.oscillation h) hr hm D.leader mode count cost)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget (s.nn _)) hΛ

theorem SparseTest.bound (Q : B.SparseTest s T h S height coef) (hq : T.quiet s) :
    A.ν.nav A.θ (B.charge height) ≤ coef * s.p (-8) * A.maximum s S := by
  have hΛ := (A.maximum_pos s S).le
  rcases Q.grid.dichotomy h with hz | hp
  · rw [B.zero_nav hz]
    exact mul_nonneg (mul_nonneg Q.nonneg (s.nn _)) hΛ
  cases Q.trial hp with
  | sample P a C q sep cap err atoms groups hc hq' hq'' positive radius small contact
      sizes single separation close range budget =>
    obtain ⟨_, hr, hm⟩ := P.relative a hq
    apply le_trans (Sparse.family_pressure s A.ν A.θ (B.charge height) (P.probe s)
      (fun _ => rfl) (B.normalization h height) atoms groups positive hc hq' hq''
      (A.floor_le s S) contact sizes (Q.grid.oscillation h) hr hm D.leader radius small
      single separation close range)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget (s.nn _)) hΛ

end Frame.Windows
end
end SFM.LiveProgress
