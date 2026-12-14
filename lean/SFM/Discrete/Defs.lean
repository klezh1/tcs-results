module

public import SFM.Sphere
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi

/-!
# Finite differences for the discrete width comparison

The spatial coordinates index the measured fields. The other coordinate,
time, multiplies the target direction. Integer translations in the original
label space will allow the comparison of central differences.
-/

@[expose] public section

namespace SFM.Discrete

open Finset

noncomputable section

variable {α ι : Type*}

/-- Integer interval of radius `R` centered at zero. -/
def span (R : ℕ) : Finset ℤ := Icc (-(R : ℤ)) (R : ℤ)

theorem mem_span {t : ℤ} {R : ℕ} : t ∈ span R ↔ |t| ≤ (R : ℤ) := by
  rw [span, mem_Icc, abs_le]

/-- Product cube, used both in label space and in the space of measured fields. -/
def cube (ι : Type*) [Fintype ι] [DecidableEq ι] (R : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun _ : ι => span R)

theorem mem_cube [Fintype ι] [DecidableEq ι] {z : ι → ℤ} {R : ℕ} :
    z ∈ cube ι R ↔ ∀ a, z a ∈ span R := Fintype.mem_piFinset

/-- The maximum absolute coordinate. -/
def radius [Fintype ι] (z : ι → ℤ) : ℕ := univ.sup (fun a => (z a).natAbs)

theorem le_radius [Fintype ι] (z : ι → ℤ) (a : ι) : (z a).natAbs ≤ radius z :=
  le_sup (f := fun b => (z b).natAbs) (mem_univ a)

theorem radius_le_iff [Fintype ι] {z : ι → ℤ} {R : ℕ} :
    radius z ≤ R ↔ ∀ a, (z a).natAbs ≤ R := by
  simp [radius]

/-- Width of one time step of the test function in spatial units. -/
def speed (ι : Type*) [Fintype ι] : ℕ := 4 * Fintype.card ι

theorem speed_pos (ι : Type*) [Fintype ι] [Nonempty ι] : 0 < speed ι :=
  Nat.mul_pos (by decide) Fintype.card_pos

/-- A compactly supported test function with cubical spatial sections. -/
def cone [Fintype ι] (R : ℕ) (t : ℤ) (z : ι → ℤ) : ℝ :=
  (max (0 : ℤ) ((R : ℤ) - (speed ι : ℤ) * |t| - (radius z : ℤ)) : ℤ)

/-- A coordinate unit vector. -/
def unitVec [DecidableEq ι] (a : ι) : ι → ℤ := fun j => if j = a then 1 else 0

/-- Central second difference along an integer direction. -/
def central (h : (α → ℤ) → ℝ) (x d : α → ℤ) : ℝ :=
  h (x + d) + h (x - d) - 2 * h x

def timeDiff (F : ℤ → (ι → ℤ) → ℝ) (t : ℤ) (z : ι → ℤ) : ℝ :=
  F (t + 1) z + F (t - 1) z - 2 * F t z

def laplace [Fintype ι] [DecidableEq ι] (F : ℤ → (ι → ℤ) → ℝ)
    (t : ℤ) (z : ι → ℤ) : ℝ :=
  ∑ a, central (F t) z (unitVec a)

/-- Retain the second time difference only away from the middle slice. -/
def weight [Fintype ι] (R : ℕ) (t : ℤ) (z : ι → ℤ) : ℝ :=
  if t = 0 then 0 else timeDiff (cone R) t z

def Dominates [Fintype ι] (d : α → ℤ) (W : ι → α → ℤ) : Prop :=
  ∀ i j, (d i - d j) ^ 2 ≤ ∑ a, (W a i - W a j) ^ 2

def Lattice (h : (α → ℤ) → ℝ) : Prop :=
  ∀ x y, h (x ⊔ y) + h (x ⊓ y) ≤ h x + h y

def Invariant (h : (α → ℤ) → ℝ) : Prop :=
  ∀ x (c : ℤ), h (fun i => x i + c) = h x

def UniformLipschitz (K : (α → ℝ) → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ (x y : α → ℝ) (ε : ℝ), 0 ≤ ε →
    (∀ i, |x i - y i| ≤ ε) → |K x - K y| ≤ L * ε

/-- Common argument of the centered width before averaging over translations.
The factor `card ι` keeps the spatial coefficients in the unit ℓ₁ ball. -/
def score [Fintype ι] (ρ : ℝ) (R : ℕ) (d : α → ℤ) (W : ι → α → ℤ)
    (t : ℤ) (z : ι → ℤ) : α → ℝ :=
  fun i => ρ / ((Fintype.card ι : ℝ) * (R : ℝ)) *
    ((t : ℝ) * (d i : ℝ) + ∑ a, (z a : ℝ) * (W a i : ℝ))

end

end SFM.Discrete
