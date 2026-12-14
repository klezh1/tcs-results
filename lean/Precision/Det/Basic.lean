module

public import JRP.Common
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Parameters for the binary determinant bound. The real variable r
is the target number of ones per row. In the final theorem r is
an integer at least three. It need not be an actual row degree.
-/

@[expose] public section
namespace Precision.Det
noncomputable section

def t (r : ℝ) : ℝ := r - 1
def R (r : ℝ) : ℝ := r^2
def v (r : ℝ) : ℝ := R r - t r
def gamma (r : ℝ) : ℝ := (R r / t r - 1 - Real.log (R r / t r)) / (v r)^2
def lam (r : ℝ) : ℝ := t r * R r * gamma r
def C (r : ℝ) : ℝ := r * gamma r
def u (r : ℝ) : ℝ := 2 * R r * gamma r - 1 / t r
def B (r : ℝ) : ℝ := 1 - u r - 2 * C r
def alpha (r : ℝ) : ℝ := (1 + u r - C r) / (2*r)
def L (r : ℝ) : ℝ := r / t r
def theta : ℝ := 2/5

/-- The coefficients of the quadratic majorant of log. -/
def h₀ (r : ℝ) : ℝ := Real.log (t r) - 1 - gamma r * (t r)^2
def h₁ (r : ℝ) : ℝ := 1 / t r + 2 * gamma r * t r

/-- Truncation of the inverse-degree multiplier. -/
def cap (r x : ℝ) : ℝ := min x (L r)

/-- Row contribution obtained by linearizing the squared deviation. -/
def tangent (a b x : ℝ) : ℝ :=
  2*theta*(a-1)*(a*b-x) - x*theta^2*(a-1)^2

/-- Residual paid on a single one of the binary matrix. -/
def P (r x y : ℝ) : ℝ :=
  let a := cap r x
  let b := cap r y
  B r * (a*b) + C r * (a^2*b^2) - x * Real.log a - y * Real.log b
    - B r - C r + u r * (x+y-2)
    - r * C r * (tangent a b x + tangent b a y)

variable {r : ℝ}

theorem t_pos (hr : 3 ≤ r) : 0 < t r := by
  unfold t
  linarith

theorem t_lt_R (hr : 3 ≤ r) : t r < R r := by
  unfold t R
  nlinarith

theorem R_pos (hr : 3 ≤ r) : 0 < R r :=
  (t_pos hr).trans (t_lt_R hr)

theorem v_pos (hr : 3 ≤ r) : 0 < v r :=
  sub_pos.mpr (t_lt_R hr)

theorem gamma_pos (hr : 3 ≤ r) : 0 < gamma r := by
  have hz := (one_lt_div (t_pos hr)).mpr (t_lt_R hr)
  exact div_pos (sub_pos.mpr (Real.log_lt_sub_one_of_pos (by linarith) hz.ne'))
    (pow_pos (v_pos hr) 2)

theorem cap_pos (hr : 3 ≤ r) {x : ℝ} (hx : 0 < x) : 0 < cap r x :=
  lt_min hx (div_pos (by linarith) (t_pos hr))

end
end Precision.Det
