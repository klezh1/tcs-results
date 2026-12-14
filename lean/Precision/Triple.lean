module

public import Precision.Triple.Denominator
public import Precision.Triple.Geometry
public import Precision.Triple.Unique

/-!
# Large denominators in 3-uniform hypergraphs

For each number of edges n ≥ 14 the construction has n+5 vertices.
The two LPs have unique rational optima, and the reduced denominator
of their common value is divisible by the (n−8)-th term of the
recurrence D(j+3) = D(j+2) + D(j), with D(0) = D(1) = D(2) = 1.

The rational estimate has base 73/50, whose square exceeds two. A
separate finite estimate beats the base √2 for every n ≥ 100.
For the sharper finite estimate with any base up to the positive
cubic root, see `Precision.Triple.exponential`. The exact formula for
the denominator of the unscaled optimum is `denominator_formula`.
-/

@[expose] public section
namespace Precision.Triple
open Finset

/-- An explicit finite lower bound for the largest possible reduced
denominator of a fractional vertex covering number among triple systems
with at most n distinct edges. Both objectives and both optima are
certified over ℚ. -/
theorem triple_cover (n : ℕ) (hn : 14 ≤ n) :
    ∃ (e : Fin n → Finset (Fin (n+5))) (x : Fin n → ℚ)
      (y : Fin (n+5) → ℚ) (τ : ℚ),
      (univ.image e).card = n ∧
      (∀ i, (e i).card = 3) ∧
      (∀ i j, i ≠ j → (e i ∩ e j).card ≤ 1) ∧
      (∀ v, (univ.filter fun i => v ∈ e i).card ≤ 3) ∧
      Connected e ∧
      Matching e x ∧ Cover e y ∧
      (∀ i, 0 < x i) ∧
      (∑ i, x i) = τ ∧ (∑ v, y v) = τ ∧
      (∀ x', Matching e x' → (∑ i, x' i) ≤ τ ∧ ((∑ i, x' i) = τ → x' = x)) ∧
      (∀ y', Cover e y' → τ ≤ (∑ v, y' v) ∧ ((∑ v, y' v) = τ → y' = y)) ∧
      9 * τ = ((3*n+5 : ℕ) : ℚ) + (-1 : ℚ)^(n-7) / D (n-8) ∧
      (9 * τ).den = D (n-8) ∧ D (n-8) ∣ τ.den ∧ D (n-8) ≤ τ.den ∧
      (2 : ℚ) < (73/50 : ℚ)^2 ∧ (73/50 : ℚ)^(n-10) ≤ τ.den ∧
      (100 ≤ n → 2^n < τ.den ^ 2) := by
  obtain ⟨h, hh, rfl⟩ : ∃ h, 6 ≤ h ∧ n = h+8 := ⟨n-8, by omega, by omega⟩
  refine ⟨edge h, matching h, cover h, value h, edge_count hh, edge_card hh, linear hh,
    degree_bound hh, connected hh, matching_feasible hh, cover_feasible hh, matching_pos hh,
    rfl, cover_sum h, fun x hx => ⟨matching_bound hh x hx, matching_unique hh x hx⟩,
    fun y hy => ⟨cover_bound hh y hy, cover_unique hh y hy⟩, ?_⟩
  rw [Nat.add_sub_cancel, show h+8-10 = h-2 by omega, show h+8-7 = h+1 by omega,
    show 3*(h+8)+5 = 3*h+29 by omega]
  exact ⟨value_formula hh, scaled_den hh, denominator_dvd hh, denominator_lower hh,
    (rational_base hh).1, (rational_base hh).2, fun _ => denominator_strict (by omega)⟩

end Precision.Triple
