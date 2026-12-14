module

public import JRP.Common
public import Mathlib.Data.Rat.Lemmas

/-!
The chain in the triple-cover example.  We number the chain from zero,
so `X h 0` is the first edge weight and `X h h` is the zero boundary
value.  All division in the LP certificates takes place in ℚ.
-/

@[expose] public section
namespace Precision.Triple

/-- Denominators from the three-step recurrence. -/
def D : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | j + 3 => D (j + 2) + D j

@[simp] theorem D_zero : D 0 = 1 := rfl
@[simp] theorem D_one : D 1 = 1 := rfl
@[simp] theorem D_two : D 2 = 1 := rfl

theorem D_step (j : ℕ) : D (j + 3) = D (j + 2) + D j := by
  rw [D]

theorem D_pos (j : ℕ) : 0 < D j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 | 1 | 2 => simp
    | k + 3 => rw [D_step]; exact Nat.add_pos_left (ih (k+2) (by omega)) _

theorem D_mono : Monotone D := by
  apply monotone_nat_of_le_succ
  intro j
  match j with
  | 0 | 1 => simp
  | k + 2 => rw [D_step]; omega

theorem D_lt {i j : ℕ} (h : i < j) (hj : 3 ≤ j) : D i < D j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
  rw [D_step]
  exact lt_of_le_of_lt (D_mono (show i ≤ k + 2 by omega))
    (Nat.lt_add_of_pos_right (D_pos k))

/-- A finite geometric bound valid up to and including the cubic root. -/
theorem geometric {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {t : R} (ht : 1 ≤ t) (hc : t^3 ≤ t^2 + 1) (j : ℕ) :
    t^j ≤ t^2 * (D j : R) := by
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 =>
      simp only [D_zero, Nat.cast_one, pow_zero, mul_one]
      nlinarith
    | 1 =>
      simp only [D_one, Nat.cast_one, pow_one, mul_one]
      nlinarith
    | 2 => simp
    | k + 3 =>
      calc
        t^(k+3) = t^k * t^3 := pow_add t k 3
        _ ≤ t^k * (t^2 + 1) := mul_le_mul_of_nonneg_left hc (pow_nonneg ht0 k)
        _ = t^(k+2) + t^k := by rw [pow_add, mul_add, mul_one]
        _ ≤ t^2 * D (k+2) + t^2 * D k :=
          add_le_add (ih (k+2) (by omega)) (ih k (by omega))
        _ = t^2 * D (k+3) := by rw [D_step, Nat.cast_add, mul_add]

/-- Chain weights, including the first omitted term at index `h`. -/
def X (h j : ℕ) : ℚ := (1 + (-1 : ℚ)^(h - j + 1) * D j / D h) / 3

theorem Dq_pos (h : ℕ) : (0 : ℚ) < D h := by exact_mod_cast D_pos h

theorem X_open {h j : ℕ} (hh : 6 ≤ h) (hj : j < h) :
    0 < X h j ∧ X h j < 2/3 := by
  have hx : |(-1 : ℚ)^(h - j + 1) * D j / D h| < 1 := by
    rw [abs_div, abs_mul, abs_neg_one_pow, one_mul,
      abs_of_pos (Dq_pos j), abs_of_pos (Dq_pos h), div_lt_one (Dq_pos h)]
    exact_mod_cast D_lt hj (by omega)
  rw [abs_lt] at hx
  unfold X
  constructor <;> linarith

theorem X_end (h : ℕ) : X h h = 0 := by
  have ne := (Dq_pos h).ne'
  simp [X, ne]

theorem X_start {h j : ℕ} (hh : 6 ≤ h) (hj : j ≤ 1) :
    X h j + X h (j + 1) = 2/3 := by
  have eq : D (j+1) = D j := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp
  unfold X
  rw [eq, show h - j + 1 = h - (j+1) + 1 + 1 by omega, pow_succ _ (h - (j+1) + 1)]
  ring

theorem X_step {h j : ℕ} (hj : j + 3 ≤ h) :
    X h j + X h (j+2) + X h (j+3) = 1 := by
  unfold X
  rw [D_step, Nat.cast_add, show h - j + 1 = h - (j+3) + 4 by omega,
    show h - (j+2) + 1 = h - (j+3) + 2 by omega]
  simp only [pow_succ]
  ring

theorem X_last {h : ℕ} (hh : 6 ≤ h) :
    X h (h-1) = (1 + (D (h-1) : ℚ) / D h) / 3 := by
  unfold X
  rw [show h - (h-1) + 1 = 2 by omega]
  ring

theorem X_penult {h : ℕ} (hh : 6 ≤ h) :
    X h (h-2) = (1 - (D (h-2) : ℚ) / D h) / 3 := by
  unfold X
  rw [show h - (h-2) + 1 = 3 by omega]
  ring

/-- The common edge in the closing gadget. -/
def P (h : ℕ) : ℚ := (2 - X h (h-1) - X h (h-2)) / 3

theorem P_open {h : ℕ} (hh : 6 ≤ h) : 0 < P h ∧ P h < 1 := by
  have ha := X_open hh (show h - 1 < h by omega)
  have hb := X_open hh (show h - 2 < h by omega)
  unfold P
  constructor <;> linarith

theorem Q_pos {h : ℕ} (hh : 6 ≤ h) :
    0 < 1 - P h - X h (h-1) ∧ 0 < 1 - P h - X h (h-2) := by
  have e₁ : D h = D (h-1) + D (h-3) := by
    have e := D_step (h-3)
    rwa [show h-3+3 = h by omega, show h-3+2 = h-1 by omega] at e
  have e₂ : D (h-2) = D (h-3) + D (h-5) := by
    have e := D_step (h-5)
    rwa [show h-5+3 = h-2 by omega, show h-5+2 = h-3 by omega] at e
  have hs : D (h-5) < D (h-3) := D_lt (by omega) (by omega)
  have hD : 0 < 2 * (D h : ℚ) - 2 * D (h-1) - D (h-2) := by
    rw [e₁, e₂, Nat.cast_add, Nat.cast_add]
    have hlt : (D (h-5) : ℚ) < D (h-3) := by exact_mod_cast hs
    linarith
  have hq : 0 < 1 - P h - X h (h-1) := by
    unfold P
    rw [X_penult hh, X_last hh]
    have hd := Dq_pos h
    field_simp
    linarith
  have hle : X h (h-2) ≤ X h (h-1) := by
    rw [X_penult hh, X_last hh]
    have a := div_pos (Dq_pos (h-1)) (Dq_pos h)
    have b := div_pos (Dq_pos (h-2)) (Dq_pos h)
    linarith
  exact ⟨hq, by linarith⟩

end Precision.Triple
