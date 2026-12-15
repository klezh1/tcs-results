module

public import SFM.BaseFieldSlope
import Mathlib.Tactic.Positivity

/-!
# Exact and quantitative geometry of all primary folds

After `k` rounds of taking the distance from the midpoint, the field is
the rounded ramp on the residual span, evaluated at a point reached by
`k` valley maps. Its strict signs certify a separated pair of original
coordinates. The terminal fold has constant output.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Folds Widths
noncomputable section

variable {ε x y ζ : ℝ} {n k : ℕ}

def walk (ε ζ : ℝ) (n : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k+1 => valley ε (span ζ (n-(k+1))) (walk ε ζ n x k)

def folded (ε ζ : ℝ) (n : ℕ) (x : ℝ) (k : ℕ) :=
  if k ≤ n then roundRamp ε ζ (n-k) (walk ε ζ n x k) else ζ / 2

def offset (ε ζ : ℝ) (n : ℕ) (x : ℝ) (k : ℕ) :=
  folded ε ζ n x k - span ζ (n-k) / 2

theorem walk_range (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hx : 0 ≤ x) (hx' : x ≤ span ζ n) (hk : k ≤ n) :
    0 ≤ walk ε ζ n x k ∧ walk ε ζ n x k ≤ span ζ (n-k) := by
  induction k with
  | zero => exact ⟨hx, hx'⟩
  | succ k ih =>
    obtain ⟨ht, ht'⟩ := ih (by omega)
    rw [show n-k = n-(k+1)+1 by omega, span_succ] at ht'
    rw [walk]
    exact ⟨valley_nonneg hε _ _, valley_upper he hε (span_pos hζ _).le ht ht'⟩

theorem walk_lip (hε : ε < 1) (ζ : ℝ) (n : ℕ) (x y : ℝ) (k : ℕ) :
    |walk ε ζ n x k - walk ε ζ n y k| ≤ stretch ε k * |x - y| := by
  induction k with
  | zero => simp [walk, stretch]
  | succ k ih =>
    rw [walk, walk, stretch_succ, mul_comm (stretch ε k), mul_assoc]
    exact (valley_lip hε _ _ _).trans
      (mul_le_mul_of_nonneg_left ih (inv_pos.mpr (sub_pos.mpr hε)).le)

theorem folded_start (ε ζ : ℝ) (n : ℕ) (x : ℝ) :
    folded ε ζ n x 0 = roundRamp ε ζ n x := by simp [folded, walk]

theorem folded_end (ε ζ : ℝ) (n : ℕ) (x : ℝ) :
    folded ε ζ n x (n+1) = ζ / 2 := by simp [folded]

theorem offset_abs (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hx : 0 ≤ x) (hx' : x ≤ span ζ n) (hk : k ≤ n) :
    |offset ε ζ n x k| ≤ span ζ (n-k) / 2 := by
  obtain ⟨ht, ht'⟩ := walk_range he hε hζ hx hx' hk
  have hr := ramp_range he hε hζ ht ht'
  rw [offset, folded, ite_eq_left hk, abs_le]
  constructor <;> linarith

private theorem offset_step (ε ζ : ℝ) (x : ℝ) (hk : k < n) :
    let w := walk ε ζ n x k
    let m := span ζ (n-(k+1))
    let v := roundRamp ε ζ (n-(k+1)) (valley ε m w)
    offset ε ζ n x k = if w ≤ m then -v else v := by
  rw [offset, folded, ite_eq_left hk.le, show n-k = n-(k+1)+1 by omega, span_succ]
  simp only [roundRamp]
  split <;> ring

theorem folded_next (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hx : 0 ≤ x) (hx' : x ≤ span ζ n) (hk : k ≤ n) :
    folded ε ζ n x (k+1) = |offset ε ζ n x k| := by
  rcases eq_or_lt_of_le hk with rfl | h
  · rw [folded_end, offset, folded, ite_eq_left (le_refl _), Nat.sub_self,
      span_zero, roundRamp]
    split
    · rw [abs_of_nonpos (by linarith : 0 - ζ / 2 ≤ 0)]; ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ ζ - ζ / 2)]; ring
  obtain ⟨ht, ht'⟩ := walk_range he hε hζ hx hx' h
  rw [walk] at ht ht'
  have hr := (ramp_range he hε hζ ht ht').1
  rw [folded, ite_eq_left (show k+1 ≤ n from h), walk, offset_step ε ζ x h]
  split
  · rw [abs_neg, abs_of_nonneg hr]
  · rw [abs_of_nonneg hr]

private theorem offset_positive (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hx : 0 ≤ x) (hx' : x ≤ span ζ n) (hk : k < n)
    (hp : 0 < offset ε ζ n x k) :
    let m := span ζ (n-(k+1))
    m + ε * m < walk ε ζ n x k := by
  obtain ⟨ht, ht'⟩ := walk_range he hε hζ hx hx' hk
  rw [walk] at ht ht'
  have hr := (ramp_range he hε hζ ht ht').1
  rw [offset_step ε ζ x hk] at hp
  split at hp
  · linarith
  next h =>
    by_contra! h'
    have hm : |walk ε ζ n x k - span ζ (n-(k+1))| ≤ ε * span ζ (n-(k+1)) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
      linarith
    rw [valley_zero hm, (ramp_endpoints hε hζ _).1] at hp
    exact (lt_irrefl _) hp

private theorem offset_negative (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hx : 0 ≤ x) (hx' : x ≤ span ζ n) (hk : k < n)
    (hp : offset ε ζ n x k < 0) :
    let m := span ζ (n-(k+1))
    walk ε ζ n x k < m - ε * m := by
  obtain ⟨ht, ht'⟩ := walk_range he hε hζ hx hx' hk
  rw [walk] at ht ht'
  have hr := (ramp_range he hε hζ ht ht').1
  rw [offset_step ε ζ x hk] at hp
  split at hp
  next h =>
    by_contra! h'
    have hm : |walk ε ζ n x k - span ζ (n-(k+1))| ≤ ε * span ζ (n-(k+1)) := by
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
    rw [valley_zero hm, (ramp_endpoints hε hζ _).1, neg_zero] at hp
    exact (lt_irrefl _) hp
  · linarith

/-- Strict opposite signs away from the terminal mesh require a gap
before any folds or rounding. -/
theorem opposite_gap (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ)
    (hn : (n : ℝ) * ε ≤ 1 / 2)
    (hx : 0 ≤ x) (hx' : x ≤ span ζ n) (hy : 0 ≤ y) (hy' : y ≤ span ζ n)
    (hk : k < n) (hp : 0 < offset ε ζ n x k) (hm : offset ε ζ n y k < 0) :
    ε * span ζ (n-k) < 2 * |x - y| := by
  have h1 := (le_abs_self _).trans ((walk_lip hε ζ n x y k).trans
    (mul_le_mul_of_nonneg_right
      ((stretch_mono he hε hk.le).trans (stretch_le_two hε hn)) (abs_nonneg _)))
  rw [show n-k = n-(k+1)+1 by omega, span_succ]
  linarith only [h1, offset_positive he hε hζ hx hx' hk hp,
    offset_negative he hε hζ hy hy' hk hm]

variable {α : Type*}

def field (ε ζ : ℝ) (n : ℕ) (v : α → ℝ) (k : ℕ) :=
  fun i => folded ε ζ n (v i) k

def angle (ε ζ : ℝ) (n : ℕ) (v : α → ℝ) (k : ℕ) :=
  fun i => offset ε ζ n (v i) k

theorem angle_center (ε ζ : ℝ) (n : ℕ) (v : α → ℝ) (k : ℕ) :
    Recenter (field ε ζ n v k) (angle ε ζ n v k) :=
  ⟨-(span ζ (n-k) / 2), Or.inl (by funext i; rfl)⟩

theorem angle_next (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ) {v : α → ℝ}
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ span ζ n) (hk : k ≤ n) :
    field ε ζ n v (k+1) = magnitude (angle ε ζ n v k) :=
  funext fun i => folded_next he hε hζ (hv i).1 (hv i).2 hk

variable [Fintype α] [DecidableEq α]

/-- Full profile reconstruction for a rounded primary field. -/
theorem angle_full (he : 0 ≤ ε) (hε : ε < 1) (hζ : 0 < ζ) {v : α → ℝ}
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ span ζ n)
    {f : Finset α → ℝ} (hf : f ∅ = 0) (q : α → ℝ) (R : ℕ → Finset ℝ)
    (hgrid : ∀ k ≤ n, Grid (R k) q (angle ε ζ n v k)) :
    (∑ k ∈ range (n+1), ∑ t ∈ R k,
      levelGap (R k) t * profile f q (angle ε ζ n v k) t) =
      centeredWidth f q (fun i => roundRamp ε ζ n (v i)) := by
  have h := full_fold_sum hf q (n+1) (field ε ζ n v) (angle ε ζ n v) R
    (fun k _ => angle_center _ _ _ _ k) (fun _ hk => angle_next he hε hζ hv (Nat.le_of_lt_succ hk))
    (fun k hk => hgrid k (Nat.le_of_lt_succ hk)) (fun i => folded_end _ _ _ (v i))
  rw [show field ε ζ n v 0 = fun i => roundRamp ε ζ n (v i) from
    funext fun i => folded_start ε ζ n (v i)] at h
  exact h

end
end SFM.BaseField
