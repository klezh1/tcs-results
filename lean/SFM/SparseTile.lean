module
public import SFM.SparseSignature
public import SFM.SparseOrientation
import Mathlib.Tactic.Positivity

/-!
# A mixed pilot with fresh and stored signatures

The common grid subdivision count is chosen once. Its lower bound pays
for the diameter in the contact lemma. Its upper bound is used only
when the stored grid is absent.
-/

@[expose] public section
namespace SFM.Sparse
open Finset Budget BaseField
noncomputable section

def tileFactor (m : ℕ) (a c : ℝ) := max (2*c) (distortion m a)

def divisions (m : ℕ) (a c C ε : ℝ) :=
  1024 * loss C ε * C * tileFactor m a c

theorem divisions_ge {m : ℕ} {a c C ε : ℝ} (hc : 1 ≤ c) (hC : 1 ≤ C)
    (he : 0 < ε) (he' : ε < 1) : 1 ≤ divisions m a c C ε := by
  have h1 := loss_ge hC he he'
  have h2 : 1 ≤ tileFactor m a c :=
    le_trans (by linarith only [hc] : 1 ≤ 2*c) (le_max_left _ _)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num) h1) hC) h2

variable {s : Scale} {A a c C ε R : ℝ} {m : ℕ}

theorem divisions_small {r : ℝ} (hs : Clearance s R C ε r) (hc : 1 ≤ c) {B : ℝ}
    (hb : divisions m a c C ε ≤ B) :
    tileFactor m a c * (R / B) ≤ R / (1024 * loss C ε * C) := by
  have hR := (target_pos s r).trans_le hs.large
  have hp : 0 < divisions m a c C ε := zero_lt_one.trans_le (divisions_ge hc hs.factor hs.positive hs.less)
  have hl := zero_lt_one.trans_le (loss_ge hs.factor hs.positive hs.less)
  have hC := zero_lt_one.trans_le hs.factor
  have hp' := hp.trans_le hb
  rw [le_div_iff₀ (by positivity), ← mul_div_assoc, div_mul_eq_mul_div,
    div_le_iff₀ hp']
  exact le_trans (by unfold divisions; exact le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hb hR.le)

theorem divisions_large (hu : 0 < A) (ha : A ≤ s.p 1) (hR : 0 ≤ R) :
    R ≤ s.p 1 * (R / A) := by
  rw [← mul_div_assoc,le_div_iff₀ hu,mul_comm R A]
  exact mul_le_mul_of_nonneg_right ha hR

variable {χ ι Z : Type} [Fintype χ] {n d : ℕ} {E : Finset χ} {he : E.Nonempty}
  {ζ r b : ℝ} {lift : ι ↪ χ} {q w : ι → ℝ} {l : χ → χ → ℝ}
  {v : Data χ n} {raw M : ι → ι → ℝ} {z : Z → ι → ℝ}

def freshFields (lift : ι ↪ χ) (r a ε ζ : ℝ) (d : ℕ) (v : Data χ n) :=
  plain (fun t => entry r a ε ζ d v t ∘ lift)

/-- Either one stored signature per window, or no common slots when
the period is greater than the inverse cube root of the input size. -/
theorem Series.tile (H : Series s E he l r a ε ζ b d v)
    (live : Live s lift q w raw l r) (hl : Layers.IsPseudometric l)
    (hw : ∀ i, w i ≤ s.p (-15872000))
    (hM : ∀ i j, basal s w q raw i j ≤ M i j ∧
      M i j ≤ max (basal s w q raw i j) (s.p (-14911999)))
    (hc : 1 ≤ c) (hz : ∀ i j, ∃ k, M i j ≤ c * |z k i - z k j|)
    (hs : Clearance s R C ε r)
    (hb : divisions (Fintype.card χ) a c C ε ≤ A) (ha : A ≤ s.p 1)
    {i j : ι} (e : Match (R / A) q (freshFields lift r a ε ζ d v) i j)
    (e' : R ≤ s.n ^ ((-1:ℝ)/3) → Match (R / A) q z i j) :
    M i j ≤ c * (R / A) ∧
    contract E he l (lift i) (lift j) ≤ R / (1024 * loss C ε * C) := by
  have hR := (target_pos s r).trans_le hs.large
  have hp := zero_lt_one.trans_le ((divisions_ge hc hs.factor hs.positive hs.less).trans hb)
  have hu := (div_pos hR hp).le
  have ht := diameter_plus live hw (hM i j).2 hc (hz i j) (divisions_large hp ha hR.le) e e'
  refine ⟨ht, le_trans ?_ (divisions_small hs hc hb)⟩
  refine (le_max_right _ _).trans (H.cover live hl hs.rate.le i j ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left ((hM i j).1.trans ht) zero_le_two).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu))
  · intro t
    have hdiff := e.diff (some t)
    have hD := distortion_ge (Fintype.card χ) H.grid.span.slope_pos H.grid.span.slope_max
    exact (mul_le_mul_of_nonneg_left hdiff
      ((by norm_num : (0:ℝ) ≤ 8).trans hD)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hu)

end
end SFM.Sparse
