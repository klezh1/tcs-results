module
public import SFM.SparseResidual
import Mathlib.Tactic.Positivity

/-!
# Energy of sparse trials at one stored shift

The probability estimate is taken over the new strip and fresh grid
phase only. The constant shift contribution may belong to an already
installed pilot and need not be tested. The comparison distribution
uses no information from the unknown table.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField Widths SlabSlack FiniteMenu
noncomputable section

variable {ι : Type} {Y : Type*} [Fintype ι] [DecidableEq ι]
  {K m k : ℕ} {q : ι → ℝ} {R : ℕ → ℝ} {h : ℕ → ℕ}
  {D : Finset ι} {φ : ℕ → ι → ℝ} {ζ δ : ℝ}
  (P : Plan q φ K m h R ζ D δ k) (i : Families K) (u : Rows m)
  {f : Finset ι → ℝ} {y : Region (R i.1) i.2 u q → ℝ}
  {B J : ℝ} {E : Y → ℝ} {ν : Law Y}

def value (f : Finset ι → ℝ) (y : Region (R i.1) i.2 u q → ℝ)
    (B J : ℝ) (E : Y → ℝ) (x : P.Ticket i u × Y) :=
  (J + B) + R i.1 * P.residuals i u f y x.1 + E x.2 + R i.1 * P.mass i u f x.1

theorem comparison_energy (hy : IsBase (restricted (R i.1) i.2 u q f) y)
    (hp : 0 < P.survey.bill f i u)
    (hc : (P.law i u).mean (fun j => R i.1 * P.residuals i u f y j) ≤ J)
    (hb : B ≤ 2*J) (he : ν.mean E ≤ J) :
    0 < J ∧ P.survey.bill f i u ≤ J ∧
      (joint (P.law i u) ν).mean (P.value i u f y B J E) ≤ 6*J := by
  have hm := P.average i u f
  have hR := (P.deck.bands _ i.1.isLt).positive
  have hh : P.survey.bill f i u ≤ J := hm.symm.le.trans
    (((P.law i u).mono (fun j _ => mul_le_mul_of_nonneg_left
      (P.mass_le_residuals i u hy j) hR.le)).trans hc)
  refine ⟨hp.trans_le hh,hh,?_⟩
  unfold value
  rw [Law.mean_add,Law.mean_add,Law.mean_add,Law.mean_const,
    joint_left _ _ (fun j => R i.1 * P.residuals i u f y j), joint_right _ _ E,
    joint_left _ _ (fun j => R i.1 * P.mass i u f j),hm]
  linarith only [hc,hb,he,hh]

theorem quality {L r : ℕ}
    (hf : IsSubmodular f) (hy : IsBase (restricted (R i.1) i.2 u q f) y)
    (hp : 0 < P.survey.bill f i u)
    (hc : (P.law i u).mean (fun j => R i.1 * P.residuals i u f y j) ≤ J)
    (hb : 0 ≤ B ∧ B ≤ 2*J) (he : ν.mean E ≤ J)
    (hn : ∀ x ∈ ν.support, 0 ≤ E x)
    (out : PublicDraw (Fin r → P.Ticket i u × Y) L)
    (ho : out.abstractLaw =
      trials ((P.fresh i u ν hf hp).publicDraw (P.fresh_covers i u ν hf hp)) r) :
    Trial.Quality out (P.fresh i u ν hf hp) (cutoff (h i.1))
      (P.value i u f y B J E) (6*J) := by
  obtain ⟨hj,_,hmean⟩ := P.comparison_energy i u hy hp hc hb.2 he
  refine Trial.quality_of_law out _ ho (by positivity) ?_ hmean
  intro x hx
  have hR := (P.deck.bands _ i.1.isLt).positive
  have hm := P.mass_nn i u hf x.1
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hj.le hb.1)
    (mul_nonneg hR.le (hm.trans (P.mass_le_residuals i u hy x.1))))
    (hn x.2 (mem_product.mp hx).2)) (mul_nonneg hR.le hm)

end
end SFM.Sparse.Parity.Plan
