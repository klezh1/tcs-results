module

public import SFM.FrozenBankPacked
public import SFM.CenterUpdateCross
public import SFM.FiniteMenuDiameter

/-!
# Shared primary coordinates for an ordinary epoch

The public raw table depends only on the epoch and the chosen depth.
For every admissible reset, the current bank agrees off the marks when
the population covers the transition budget. Below that population
threshold the whole population is small enough to be refreshed.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch
open Finset Budget BaseField Repair
noncomputable section

variable {V L Ω : Type*} [Fintype V] [Fintype L] [Fintype Ω] [DecidableEq V]
    {s : Scale} {n : ℕ}

theorem frozen_primary (E : Host.Epoch s n V L Ω) (d : ℕ)
    (hA : 2 * (bins (Fintype.card V) : ℝ) ≤ s.p 64) :
    ∃ r : Fin (d+1) → RampSlot (Fintype.card V) → V → ℝ,
      ∀ (R T : E.Row) (Z : Finset V) (W : E.Watch R T Z),
        (Z.card : ℝ) ≤ s.p 2240000 → (∀ i ∉ Z, R.visit.rep E.order i = i) →
      ∃ S : Bank W.current.G.base (s.p 64) (Dyadic.unit d) d,
        (∀ j : Fin (d+1), 4 * s.p (-15872000) < BaseField.span (Dyadic.unit d) j.val →
          ∀ z i, (S j).raw z i = 0) ∧
        (∀ j z i, s.p 2240064 ≤ (Fintype.card V : ℝ) → i ∉ Z → (S j).raw z i = r j z i) := by
  obtain ⟨r,hr⟩ := Frozen.all_scales E.primary_geometry (Dyadic.unit_pos d) hA
    (4 * s.p (-15872000)) d
  refine ⟨r,?_⟩
  intro R T Z W hz hu
  have H : Frozen.Transfer E.primary W.current.G.base Z :=
    ⟨W.base_geometry,⟨_,mem_compl.mpr W.low⟩,fun _ hi _ hj ↦ W.compare_primary hu hi hj⟩
  obtain ⟨S,hs,he⟩ := hr _ _ H (LiveProgress.Reset.diameter W.current)
  refine ⟨S,hs,?_⟩
  intro j z i hN hi
  apply he j z i _ hi
  exact (mul_le_mul_of_nonneg_left hz (s.nn 64)).trans ((s.mul 64 2240000).le.trans hN)

end
end SFM.CenterUpdate.Host.Epoch
