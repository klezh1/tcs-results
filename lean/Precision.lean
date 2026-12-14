module

public import Precision.Mask
public import Precision.Packing
public import Precision.Triple
public import Precision.Det
public import Precision.Plane

/-!
Set cover from inverse-positive sign matrices.
The construction uses k+2 columns and 2k+1 rows, with unit costs.
The optimum LP vertex and positive dual are specified.  The search
hardness reduction and existence of the input matrices are separate
mathematical arguments in the companion paper.
-/

@[expose] public section
namespace Precision
open Finset
open scoped Classical
noncomputable section

theorem near_integral_cover {ι : Type} [Fintype ι] [Nonempty ι] (a : Signs ι)
    {K : ℚ} (hK : 0 < K) (h : K ≤ a.σ) :
    BooleanMatrix a.A ∧
    Fintype.card (Signs.Col ι) = Fintype.card ι + 2 ∧
    Fintype.card (Signs.Row ι) = 2 * Fintype.card ι + 1 ∧
    0 < a.δ ∧ a.δ < 1/K ∧
    Covers a.A a.primal ∧
    (∀ j, 0 < a.primal j ∧ a.primal j < 1) ∧
    (∀ i, ∑ j, a.A i j * a.primal j = 1) ∧
    (∑ j, a.primal j) = 2 - a.δ ∧
    TightDual a.A a.dual ∧
    (∑ i, a.dual i) = 2 - a.δ ∧
    (∀ x, Covers a.A x → 2 - a.δ ≤ ∑ j, x j) ∧
    (∀ x, Covers a.A x → (∑ j, x j) ≤ 2 - a.δ → x = a.primal) ∧
    (∃ x, Covers a.A x ∧ ZeroOne x ∧ ∑ j, x j = 2) ∧
    (∀ x, Covers a.A x → ZeroOne x → 2 ≤ ∑ j, x j) := by
  have hm := Signs.matdims (ι := ι)
  exact ⟨a.boolean, hm.2, hm.1, a.δ_pos, a.δ_le hK h, a.primal_covers,
    a.primal_open, a.primal_tight, a.primal_cost, a.dual_tight, a.dual_cost,
    fun _ => a.lp_bound, fun _ => a.unique, ⟨_, a.pair_is_cover⟩,
    fun _ => a.integer_bound⟩

/-- Complementary incidence pattern for unweighted packing. -/
theorem near_integral_packing {ι : Type} [Fintype ι] [Nontrivial ι] (a : Signs ι)
    (hs : 1 < a.σ) :
    BooleanMatrix a.P ∧
    0 < a.ε ∧ a.ε = 1/a.σ ∧ a.ε < 1 ∧
    Packs a.P a.pack ∧
    (∀ j, 0 < a.pack j ∧ a.pack j < 1) ∧
    (∀ i, ∑ j, a.P i j * a.pack j = 1) ∧
    (∑ j, a.pack j) = 2 + a.ε ∧
    TightDual a.P a.packDual ∧
    (∑ i, a.packDual i) = 2 + a.ε ∧
    (∀ x, Packs a.P x → ∑ j, x j ≤ 2 + a.ε) ∧
    (∀ x, Packs a.P x → 2 + a.ε ≤ (∑ j, x j) → x = a.pack) ∧
    (∃ x, Packs a.P x ∧ ZeroOne x ∧ ∑ j, x j = 2) ∧
    (∀ x, Packs a.P x → ZeroOne x → ∑ j, x j ≤ 2) := by
  have hp : Packs a.P a.pack :=
    ⟨fun j => ((a.pack_open hs) j).1.le, fun i => (a.pack_tight i).le⟩
  exact ⟨a.pack_boolean, a.ε_pos, rfl, a.ε_lt hs, hp, a.pack_open hs,
    a.pack_tight, a.pack_cost, a.packing_dual_tight, a.pack_dual_cost,
    fun _ => a.pack_bound, fun _ => a.pack_unique, ⟨_, a.two_pack⟩,
    fun _ => a.pack_integer_bound hs⟩

end
end Precision
