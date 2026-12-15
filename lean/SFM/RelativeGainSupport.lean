module
public import SFM.ExperimentBudget
public import Mathlib.Data.Fintype.Sum

/-!
# Reading a latent word on the support of the launch posterior

A word is interpreted using the public graph at the launch node. The same
slot can have a different meaning at an unrelated node of the tree, even
when both words have identical symbols. To apply a whole-space entropy
theorem we give zero-weight states their own fictitious symbols. This
changes neither the prior nor any posterior entropy charge.
-/

@[expose] public section

namespace SFM.RelativeGain

open Finset Resample Movement
open scoped Classical

noncomputable section

variable {Ω T U Y : Type*} {Z : U → Type*} [Fintype Ω]
variable (μ : Law Ω) (τ : Ω → T) (R : Records Ω U Z)

/-- A record that determines an event on the positive prior support. -/
def Reads (r : Ω → Y) (E : Ω → Prop) : Prop :=
  ∀ a b, 0 < μ.p a → 0 < μ.p b → r a = r b → (E a ↔ E b)

def tag (r : Ω → Y) (a : Ω) : Y ⊕ Ω :=
  if 0 < μ.p a then Sum.inl (r a) else Sum.inr a

def complete : Records Ω U (fun l => Z l ⊕ Ω) :=
  ⟨fun l => tag μ (R.record l), R.unit, R.positive⟩

theorem decode (r : Ω → Y) (E : Ω → Prop) (h : Reads μ r E) :
    ∃ s : Finset (Y ⊕ Ω), ∀ a, E a ↔ tag μ r a ∈ s := by
  refine ⟨(univ.filter E).image (tag μ r), ?_⟩
  intro a
  constructor
  · intro ha
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
  · intro ha
    obtain ⟨b, hb, he⟩ := mem_image.mp ha
    have hbe := (mem_filter.mp hb).2
    by_cases hp : 0 < μ.p a <;> by_cases hq : 0 < μ.p b <;>
      simp only [tag, hp, hq, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at he
    · exact (h b a hq hp he).mp hbe
    · exact he ▸ hbe

theorem tag_left (r : Ω → Y) {w : Ω → ℝ} (hw : ∀ a, μ.p a = 0 → w a = 0) (y : Y) :
    lawOf (tag μ r) w (.inl y) = lawOf r w y := by
  apply sum_congr rfl
  intro a _
  rcases (μ.nonneg a).eq_or_lt with ha | ha
  · simp [hw a ha.symm]
  · simp [flag, tag, ha]

theorem tag_right (r : Ω → Y) {w : Ω → ℝ} (hw : ∀ a, μ.p a = 0 → w a = 0) (x : Ω) :
    lawOf (tag μ r) w (.inr x) = 0 := by
  apply sum_eq_zero
  intro a _
  rcases (μ.nonneg a).eq_or_lt with ha | ha
  · simp [hw a ha.symm]
  · simp [flag, tag, ha]

theorem tag_cost [Fintype Y] (r : Ω → Y) (a : Ω) :
    cost μ τ (tag μ r) a = cost μ τ r a := by
  have hp : ∀ x, μ.p x = 0 → μ.p x = 0 := fun _ h => h
  have hk : ∀ x, μ.p x = 0 → kernel μ τ a x = 0 := by
    intro x hx
    simp [kernel, hx]
  unfold cost
  rw [Fintype.sum_sum_type]
  simp only [tag_left μ r hp, tag_left μ r hk, tag_right μ r hp, tag_right μ r hk]
  simp [divergence]

theorem tag_entropy [Fintype Y] (r : Ω → Y) {w : Ω → ℝ}
    (hw : ∀ x, μ.p x = 0 → w x = 0) :
    entropy (tag μ r) w = entropy r w := by
  unfold entropy
  rw [Fintype.sum_sum_type]
  simp [tag_left μ r hw, tag_right μ r hw]

variable (G : Ω → Prop) (X Y₀ : Ω → Bool)

/-- Exact signed-pair access is needed only on a reached node. -/
def LocalCover (C : ℝ) : Prop :=
  0 < gap G X Y₀ μ.p →
    ∃ l, R.unit l ≤ gap G X Y₀ μ.p * C ∧
      ∀ o, Reads μ (R.record l) (oriented G X Y₀ o)

theorem covered {C : ℝ} (h : LocalCover μ R G X Y₀ C) :
    Covered μ (complete μ R) G X Y₀ C := by
  intro hg
  obtain ⟨l, hl, ho⟩ := h hg
  exact ⟨l, hl, fun o => decode μ _ _ (ho o)⟩

variable [Fintype U] [∀ l, Fintype (Z l)]

theorem spent_eq (a : Ω) : spent μ τ (complete μ R) a = spent μ τ R a := by
  simp only [spent, complete, tag_cost]

theorem energy_eq {ι : Type*} [Fintype ι] (A : ι → Ω → Bool) (b n : ℝ) {w : Ω → ℝ}
    (hw : ∀ x, μ.p x = 0 → w x = 0) :
    energy A (complete μ R) b n w = energy A R b n w := by
  simp only [energy, potential, complete, tag_entropy μ _ hw]

theorem joint {a : Ω} {J C : ℝ} (hj : spent μ τ R a ≤ J)
    (hcov : LocalCover μ R G X Y₀ C) :
    |gap G X Y₀ (kernel μ τ a) - gap G X Y₀ μ.p| +
      |contrast G X Y₀ (kernel μ τ a) - contrast G X Y₀ μ.p| ≤
      2 * (gap G X Y₀ μ.p * rate (C * J)) := by
  rw [← spent_eq] at hj
  exact gap_contrast_motion μ τ _ G X Y₀ hj (covered μ R G X Y₀ hcov)

theorem joint_oriented {a : Ω} {J C : ℝ} (hj : spent μ τ R a ≤ J)
    (hcov : LocalCover μ R G X Y₀ C) (o : Bool) :
    |prob (kernel μ τ a) (oriented G X Y₀ o) - prob μ.p (oriented G X Y₀ o)| ≤
      gap G X Y₀ μ.p * rate (C * J) := by
  rw [← spent_eq] at hj
  exact joint_motion μ τ _ G X Y₀ hj (covered μ R G X Y₀ hcov) o

end

end SFM.RelativeGain
