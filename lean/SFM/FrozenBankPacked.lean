module

public import SFM.FrozenBankInstall
public import SFM.BaseFieldSeparation
import Mathlib.Tactic.Positivity

/-!
# One public table for all resets at all scales

Quantifier order matters. Each scale's public entries are chosen from
the birth geometry alone. They agree with the current entries off the
marks whenever the marked count fits the transition budget. A larger
marked count does not obstruct existence of the current bank. Scales
above a common diameter bound have zero entries for every reset.
-/

@[expose] public section
namespace SFM.BaseField.Frozen
open Finset
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {ν μ : α → α → ℝ} {Z : Finset α}
    {a A C ζ : ℝ}

local notation "N" => Fintype.card α

def install (H : Transfer ν μ Z) (S : Seed ν a A) (F : Seed μ a A)
    {f : RampSlot N → Code N} (hf : Function.Surjective f)
    (ha : 0 < a) (hA : 2 * (bins N : ℝ) ≤ A) (hz : A * (Z.card : ℝ) ≤ N) :
    Stratum μ a A where
  x z := H.coord S F (f z)
  t z := Transfer.threshold S (f z)
  range z := H.coord_range S F ha (f z)
  lip z := H.coord_lip S F (f z)
  sparse z := H.coord_sparse S F ha hA hz (f z)
  witness := by
    intro i j hij
    obtain ⟨y,hy⟩ := H.coord_witness S F ha hA i j hij
    obtain ⟨z,rfl⟩ := hf y
    exact ⟨z,hy⟩

omit [DecidableEq α] in
theorem empty_scale (h : Anchor.Geometry univ μ) (ha : 0 < a)
    (hA : 2 * (bins N : ℝ) ≤ A) (ht : ∀ i j, μ i j < a) :
    ∃ S : Stratum μ a A, ∀ z i, S.raw z i = 0 := by
  have hp := enough hA
  have hz : transition (fun _ : α ↦ 0) 0 (a / A) = ∅ := by
    ext i
    simp [transition]
  let S : Stratum μ a A :=
    { x := fun _ _ ↦ 0
      t := fun _ ↦ 0
      range := fun _ _ ↦ ⟨le_rfl,by positivity⟩
      lip := fun _ i j ↦ by simpa only [sub_self,abs_zero] using Sparse.nn h i j
      sparse := fun _ ↦ by rw [hz,card_empty,Nat.cast_zero,mul_zero]; positivity
      witness := fun i j hij ↦ False.elim ((ht i j).not_ge hij) }
  exact ⟨S,fun _ _ ↦ ramp_left ha.le hp.le le_rfl⟩

theorem scale (h : Anchor.Geometry univ ν) (ha : 0 < a)
    (hA : 2 * (bins N : ℝ) ≤ A) (C : ℝ) :
    ∃ r : RampSlot N → α → ℝ, ∀ μ Z, Transfer ν μ Z → (∀ i j, μ i j ≤ C) →
      ∃ S : Stratum μ a A, (C < a → ∀ z i, S.raw z i = 0) ∧
        (A * (Z.card : ℝ) ≤ N → ∀ z i, i ∉ Z → S.raw z i = r z i) := by
  by_cases ht : C < a
  · refine ⟨fun _ _ ↦ 0,?_⟩
    intro μ Z H hb
    obtain ⟨S,hS⟩ := empty_scale H.geo ha hA fun i j ↦ (hb i j).trans_lt ht
    exact ⟨S,fun _ ↦ hS,fun _ z i _ ↦ hS z i⟩
  obtain ⟨S⟩ := seed h ha hA
  obtain ⟨f,hf⟩ := decoder N
  refine ⟨fun z ↦ S.record (f z),?_⟩
  intro μ Z H _
  by_cases hz : A * (Z.card : ℝ) ≤ N
  · obtain ⟨F⟩ := seed H.geo ha hA
    exact ⟨install H S F hf ha hA hz,fun ht' ↦ (ht ht').elim,
      fun _ z _ hi ↦ H.same S F ha hA (f z) hi⟩
  obtain ⟨F⟩ := stratum_exists H.geo ha hA
  exact ⟨F,fun ht' ↦ (ht ht').elim,fun hz' ↦ (hz hz').elim⟩

theorem all_scales (h : Anchor.Geometry univ ν) (hζ : 0 < ζ)
    (hA : 2 * (bins N : ℝ) ≤ A) (C : ℝ) (d : ℕ) :
    ∃ r : Fin (d+1) → RampSlot N → α → ℝ,
      ∀ μ Z, Transfer ν μ Z → (∀ i j, μ i j ≤ C) →
      ∃ S : Bank μ A ζ d, (∀ j, C < span ζ j.val → ∀ z i, (S j).raw z i = 0) ∧
        (∀ j z i, A * (Z.card : ℝ) ≤ N → i ∉ Z → (S j).raw z i = r j z i) := by
  choose r hr using fun j : Fin (d+1) ↦ scale h (span_pos hζ j.val) hA C
  refine ⟨r,?_⟩
  intro μ Z H hb
  choose S hs using fun j ↦ hr j μ Z H hb
  exact ⟨S,fun j ↦ (hs j).1,fun j z i hz hi ↦ (hs j).2 hz z i hi⟩

end
end SFM.BaseField.Frozen
