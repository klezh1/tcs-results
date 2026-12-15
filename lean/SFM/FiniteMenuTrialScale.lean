module

public import SFM.FiniteMenuTrialPublic

/-!
# Changing units in a measured profile

A mesh width need not itself be a rational number. Divide the integral
and all threshold lengths by this common width in the analysis. The
public decisions and trial law are unchanged. All queries and signs
can therefore use integer tick counts.
-/

@[expose] public section
namespace SFM.FiniteMenu.Trial

open Finset Kernels SlabSlack BaseField
open scoped Classical
noncomputable section

variable {X : Type*} (P : Profile X) {δ : ℝ} (hδ : 0 < δ) {d : ℕ}

def rescale (P : Profile X) {δ : ℝ} (hδ : 0 < δ) : Profile X where
  μ := P.μ
  h := P.h / δ
  pos := div_pos P.pos hδ
  H := P.H
  nonneg := P.nonneg
  b := P.b / δ
  integral := by
    rw [← P.integral]
    unfold SlabSlack.Law.mean
    rw [sum_div]
    exact sum_congr rfl fun _ _ => by ring
  positive := div_pos P.positive hδ

theorem rescale_twice (x : X) : (rescale P hδ).twice x = P.twice x / δ := by
  simp only [Profile.twice, rescale]
  ring

theorem rescale_test (x : X) (j : ℕ) :
    ((rescale P hδ).twice x ≤ 2 ^ j * (rescale P hδ).b ↔
      P.twice x ≤ 2 ^ j * P.b) := by
  rw [rescale_twice]
  change _ / δ ≤ 2 ^ j * (P.b / δ) ↔ _
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hδ]

theorem rescale_covers (hd : P.Covers d) : (rescale P hδ).Covers d :=
  fun x hx => (rescale_test P hδ x d).mpr (hd x hx)

theorem rescale_accept (x : X) : (rescale P hδ).accept x ↔ P.accept x := by
  rw [Profile.accept, rescale_twice]
  exact div_le_div_iff_of_pos_right hδ

theorem rescale_activation (d : ℕ) (x : X) : (rescale P hδ).p d x = P.p d x :=
  BaseField.activation_congr (fun j _ => rescale_test P hδ x j)

theorem rescale_draw (hd : P.Covers d) :
    (rescale P hδ).publicDraw (rescale_covers P hδ hd) = P.publicDraw hd :=
  (rescale P hδ).public_congr _ _ rfl (fun x _ => rescale_accept P hδ x)
    (fun x _ _ => rescale_activation P hδ d x)

end
end SFM.FiniteMenu.Trial
