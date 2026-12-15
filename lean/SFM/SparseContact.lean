module
public import SFM.SparseFold
public import SFM.FoldsStrip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Geometry of the actual two-threshold masks

Opposite signs cost two ticks, so the rounding error is absorbed even
if the raw direct distance is very small. The moving endpoint costs one
more tick than its distance from zero. This also removes the additive
rounding error from its depth bound.
-/

@[expose] public section
namespace SFM.Sparse
open BaseField Finset CenterUpdate Layers Widths
noncomputable section

variable {α ι : Type*} {E : Finset α} {he : E.Nonempty}
  {l : α → α → ℝ} {x : α → ℝ} {n k : ℕ} {a ε ζ r C : ℝ}

/-- Contact scale. The constant C allows disagreement at launch to
differ by a factor C from its value at the last reset. -/
def loss (C ε : ℝ) := 8 * C / ε

def sep (R C ε r : ℝ) := R / (loss C ε * r)

theorem loss_ge (hc : 1 ≤ C) (hp : 0 < ε) (he : ε < 1) : 1 ≤ loss C ε := by
  rw [loss, le_div_iff₀ hp]
  linarith only [hc, he]

theorem sep_pos {R : ℝ} (hR : 0 < R) (hc : 1 ≤ C) (hp : 0 < ε)
    (he : ε < 1) (hr : 0 < r) : 0 < sep R C ε r :=
  div_pos hR (mul_pos (zero_lt_one.trans_le (loss_ge hc hp he)) hr)

theorem contact {R : ℝ} (hc : 1 ≤ C) (hp : 0 < ε)
    (he : ε < 1) (hr : 0 < r) : loss C ε * r * sep R C ε r = R :=
  mul_div_cancel₀ _ (mul_pos (zero_lt_one.trans_le (loss_ge hc hp he)) hr).ne'

namespace Fold

variable (h : Fold E he l a ε ζ n x) (hl : IsPseudometric l) (ha : a ≤ 1)
  (hk : k < n)
include h hl ha hk

theorem gap {i j : α} (hi : phase ε ζ n x k i < 0) (hj : 0 < phase ε ζ n x k j) :
    ε * period ζ n k ≤ 4 * contract E he l i j ∧
    |phase ε ζ n x k i - phase ε ζ n x k j| ≤ 4 * contract E he l i j := by
  obtain ⟨h1, h2⟩ := h.signs hk hi hj
  have hm := mul_le_of_le_one_left ((contract_pseudo he hl).nonneg i j) ha
  have hd := (phase_sub ε ζ n x k i j).le.trans (h.lip_at hk.le i j)
  constructor
  · linarith only [h1, (h.lip i j).trans hm]
  · linarith only [h2, hd, hm]

theorem inside {i : α} (hi : phase ε ζ n x k i < 0) :
    i ∉ E ∧ period ζ n k ≤ 8 * depth E he l i := by
  have hp := period_pos h.tick n k
  have ht := h.tick_gap hk hi.ne
  rw [abs_of_neg hi] at ht
  obtain ⟨y, hy, hd⟩ := exists_mem_eq_inf' he (l i)
  have hf := h.fixes hk.le hy
  have hbound := (phase_sub ε ζ n x k i y).le.trans (h.lip_at hk.le i y)
  rw [hf, abs_of_neg (by linarith only [hi, hp] :
    phase ε ζ n x k i - period ζ n k / 4 < 0)] at hbound
  have hm := (mul_le_of_le_one_left ((contract_pseudo he hl).nonneg i y) ha).trans
    (contract_le he l i y)
  refine ⟨fun hmem => ?_, ?_⟩
  · linarith only [h.fixes hk.le hmem, hi, hp]
  · rw [depth, hd]
    linarith only [hbound, hm, ht]

/-- The current angular charge is absorbed on an opposite pair. -/
theorem cross {i j : α} {q raw dist : ℝ}
    (hi : phase ε ζ n x k i < 0) (hj : 0 < phase ε ζ n x k j)
    (hq : |q| ≤ |phase ε ζ n x k i - phase ε ζ n x k j|)
    (hd : l i j ≤ r * raw + |q| / 16)
    (hc : 1 ≤ C) (hr : 0 < r) (hrd : raw ≤ C * dist) :
    sep (period ζ n k) C ε r ≤ dist := by
  obtain ⟨hg, hb⟩ := h.gap hl ha hk hi hj
  have hh := (contract_le he l i j).trans hd
  have hm : ε * period ζ n k ≤ 8 * (r * raw) := by linarith only [hg, hb, hq, hh, (contract_pseudo he hl).nonneg i j]
  have hp := zero_lt_one.trans_le (loss_ge hc h.positive h.lt_one)
  rw [sep, div_le_iff₀ (mul_pos hp hr), loss, div_mul_eq_mul_div,
    mul_div_assoc', le_div_iff₀ h.positive]
  linarith only [hm, mul_le_mul_of_nonneg_left hrd hr.le]

/-- It suffices to bound the diameter between each moving atom and the
chosen anchor of its tile, in the contracted metric. -/
theorem close {i z : α} {raw dist : ℝ}
    (hi : phase ε ζ n x k i < 0)
    (hd : r * raw ≤ l i z)
    (hc : 1 ≤ C) (hr : 0 < r) (hrd : dist ≤ C * raw)
    (ht : contract E he l i z ≤ period ζ n k / (1024 * loss C ε * C)) :
    dist ≤ sep (period ζ n k) C ε r / 1024 := by
  have hp := period_pos h.tick n k
  have hc' := zero_lt_one.trans_le hc
  have h1 := loss_ge hc h.positive h.lt_one
  have h2 := zero_lt_one.trans_le h1
  have h3 : 8 < 1024 * loss C ε * C := by
    linarith only [h1, le_mul_of_one_le_right h2.le hc]
  have hsmall : contract E he l i z < depth E he l i + depth E he l z := by
    have hd' := (h.inside hl ha hk hi).2
    have ht' := ht.trans_lt (div_lt_div_of_pos_left hp (by norm_num : (0 : ℝ) < 8) h3)
    linarith only [hd', ht', depth_nn he hl z]
  have heq : contract E he l i z = l i z :=
    (min_choice (l i z) (depth E he l i + depth E he l z)).resolve_right hsmall.ne
  rw [heq, le_div_iff₀ (by positivity)] at ht
  have hb := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 1024 * loss C ε * C)
  apply hrd.trans
  rw [sep, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
  linarith only [ht, hb]

end Fold

/-- The strip data refer to the scores on the quotient, where both
orders are computed. Its representatives can live on a larger space. -/
structure Strip (q φ : ι → ℝ) (l t : ℝ) : Prop where
  runs : ∃ a d c, Folds.Run q φ a d c ∧ a ≤ l ∧ l < t ∧ t ≤ d

namespace Strip

variable [Fintype ι] [DecidableEq ι] {q φ : ι → ℝ} {u t : ℝ}

def left (q φ : ι → ℝ) (u t : ℝ) := Folds.above (q - φ) u \ upperSet (q + φ) t

def right (q φ : ι → ℝ) (u t : ℝ) := upperSet (q + φ) t \ Folds.above (q - φ) u

theorem negative (h : Strip q φ u t) {i : ι} (hi : i ∈ left q φ u t) :
    φ i < 0 := by
  obtain ⟨a,d,c,hr,hu,ht,hd⟩ := h.runs
  have hh := hr.rectifies hu ht le_rfl hd
  unfold left at hi
  rw [hh.sides.1] at hi
  simp only [mem_sdiff, mem_upperSet, Pi.add_apply, Pi.sub_apply, not_le] at hi
  linarith only [hi.1,hi.2]

theorem opposed (h : Strip q φ u t) {i j : ι}
    (hi : i ∈ left q φ u t) (hj : j ∈ right q φ u t) :
    φ i < 0 ∧ 0 < φ j ∧ |q i - q j| ≤ |φ i - φ j| := by
  obtain ⟨a,d,c,hr,hu,ht,hd⟩ := h.runs
  exact Folds.strip_opposite hr hu ht hd hi hj

end Strip

end
end SFM.Sparse
