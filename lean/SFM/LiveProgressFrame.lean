module

public import SFM.LiveProgressTests
public import SFM.SlabSignals

/-!
# The data held fixed across experiments at a single decision

The posterior, reference prices, measured widths and price cap are fixed
before comparing settings. The activation tape and the alternative order can
change with the setting. The common zero test precedes every division.
-/

@[expose] public section
namespace SFM.LiveProgress

open Finset Slab SlabSlack Competitor Transport
open scoped Classical
noncomputable section

variable {α ι σ β Ω J I F : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}

/-- The retained posterior is restricted to the possible inputs at a
single live history. The common upper cap is measured in the smaller cost. -/
structure Frame (D : Layout α ι σ) (r : α ↪ β) (t : Scale ι) (Ω : Type*) where
  ν : SlabSlack.Law Ω
  V : Ω → Visit D r
  B : Ω → ℝ
  M : Ω → ℝ
  nonneg : ∀ o ∈ ν.support, 0 ≤ B o
  calibrated : ∀ o ∈ ν.support, W t.cost (balanced (V o).g) ≤ M o
  retained : ∀ o ∈ ν.support, (V o).Retained
  N : ℕ
  tail : ∀ o ∈ ν.support, (V o).low.card ≤ N

namespace Frame
variable (A : Frame D r t Ω)

def θ (o : Ω) := (A.V o).theta t (A.B o) (A.M o)
def slab (o : Ω) := slabBudget t (A.V o)
def endpoint (o : Ω) := t.g₀ * endpoints (A.V o)
def T (o : Ω) := W t.cost (balanced (A.V o).g)
def p := Slab.means A.V A.ν.support A.ν.prob

def Positive : Prop := ∀ o ∈ A.ν.support, 0 < A.θ o

/-- The observable sign of the scale is shared even though its magnitude
need not be. -/
def CommonSign : Prop :=
  ∀ o ∈ A.ν.support, ∀ u ∈ A.ν.support, A.θ o = 0 → A.θ u = 0

theorem slab_nn (o : Ω) : 0 ≤ A.slab o :=
  mul_nonneg t.w_pos.le (sum_nonneg fun z _ => (A.V o).width_nonneg z)

theorem endpoint_nn (o : Ω) : 0 ≤ A.endpoint o :=
  mul_nonneg t.g₀_pos.le (sum_nonneg fun z _ => (A.V o).endpoint_nonneg z)

theorem T_nn (o : Ω) : 0 ≤ A.T o := W_nonneg t.nonneg (balanced_total _)

theorem M_nn (o : Ω) (ho : o ∈ A.ν.support) : 0 ≤ A.M o :=
  (A.T_nn o).trans (A.calibrated o ho)

theorem θ_eq (o : Ω) : A.θ o = A.B o + A.slab o + A.endpoint o + t.κ * A.M o := rfl

theorem θ_nn (o : Ω) (ho : o ∈ A.ν.support) : 0 ≤ A.θ o := by
  rw [A.θ_eq]
  exact add_nonneg (add_nonneg (add_nonneg (A.nonneg o ho) (A.slab_nn o))
    (A.endpoint_nn o)) (mul_nonneg t.κ_pos.le (A.M_nn o ho))

/-- Equality of the incumbent with the optimum is a pointwise statement
on the retained support, irrespective of its numerical scale. -/
theorem dichotomy (hs : A.CommonSign) :
    (∀ o ∈ A.ν.support, (A.V o).U = (A.V o).f (A.V o).X) ∨ A.Positive := by
  by_cases hz : ∃ o ∈ A.ν.support, A.θ o = 0
  · obtain ⟨o, ho, he⟩ := hz
    exact Or.inl fun u hu =>
      ((A.V u).zero_scale t (A.nonneg u hu) (A.calibrated u hu)
        (A.retained u hu) (hs o ho u hu he)).2.2
  · exact Or.inr fun o ho => (A.θ_nn o ho).lt_of_ne (fun he => hz ⟨o, ho, he.symm⟩)

/-- If the incumbent is measured in a minor, it can still refer to an
original set outside the minor. Only its value uses the same offset. -/
theorem minimizer {γ : Type*} (z : Finset γ) (f : Ω → Finset γ → ℝ)
    (offset : Ω → ℝ) (x : Ω → Finset γ)
    (hx : ∀ o ∈ A.ν.support, IsMinimizer (f o) (x o))
    (hval : ∀ o ∈ A.ν.support, (A.V o).f (A.V o).X = f o (x o) - offset o)
    (hu : ∀ o ∈ A.ν.support, (A.V o).U = f o z - offset o)
    (he : ∀ o ∈ A.ν.support, (A.V o).U = (A.V o).f (A.V o).X) :
    ∀ o ∈ A.ν.support, IsMinimizer (f o) z := by
  intro o ho S
  have h := he o ho
  rw [hu o ho, hval o ho] at h
  exact (sub_left_inj.mp h).le.trans (hx o ho S)

/-- Each setting uses the same lift convention and the same world data.
No numerical upper bound on its expected slack is a field. -/
structure Setting (J : Type*) where
  μ : SlabSlack.Law J
  π : Ω → J → List ι
  b : Ω → J → α → ℝ
  orders : ∀ o ∈ A.ν.support, ∀ j ∈ μ.support, (π o j).Perm D.order
  prices : ∀ o ∈ A.ν.support, ∀ j ∈ μ.support, IsLift D.A r (A.V o).f (b o j) ∅ (π o j)
  R : ℝ
  R_nonneg : 0 ≤ R
  signed : ∀ o ∈ A.ν.support, SignedMean (μ.vector (b o) - (A.V o).b) (R * A.B o)

/-- The reference order, with a one-point activation law and zero changes. -/
def reference : A.Setting Unit where
  μ := ⟨univ, fun _ => 1, fun _ _ => zero_le_one, by simp⟩
  π := fun _ _ => D.order
  b := fun o _ => (A.V o).b
  orders := fun _ _ _ _ => .refl _
  prices := fun o _ _ _ => (A.V o).lift
  R := 0
  R_nonneg := le_rfl
  signed := by
    intro o _
    refine ⟨0, fun _ => 0, Fin.elim0, Fin.elim0, fun _ => 0, fun _ => le_rfl,
      by simp, fun i => Fin.elim0 i, ?_⟩
    funext x
    simp [SlabSlack.Law.vector, Slab.average]

namespace Setting
variable {A} (S : A.Setting J)

def family (h : A.Positive) : Family D r t Ω J where
  ν := A.ν
  μ := S.μ
  V := A.V
  π := S.π
  b := S.b
  orders := S.orders
  prices := S.prices
  B := A.B
  M := A.M
  nonneg := A.nonneg
  calibrated := A.calibrated
  positive := h
  retained := A.retained
  N := A.N
  tail := A.tail
  R := S.R
  R_nonneg := S.R_nonneg
  signed := S.signed

def delta (o : Ω) := (A.V o).activationSlack S.μ.support S.μ.prob (S.b o)

def expected := A.ν.nav A.θ S.delta

theorem delta_nn (o : Ω) (ho : o ∈ A.ν.support) : 0 ≤ S.delta o := by
  refine (A.V o).activationSlack_nonneg _ _ _ S.μ.nonneg (fun j hj => ?_)
  have h := partition_of_perm D (S.orders o ho j hj)
  exact lift_isBase D.A r (A.V o).submodular (A.V o).normalized
    (h.pairwise D.A) h.full (S.prices o ho j hj)

theorem expected_nn (h : A.Positive) : 0 ≤ S.expected :=
  A.ν.nav_nonneg h S.delta_nn

end Setting

theorem ref_delta (o : Ω) : A.reference.delta o = (A.V o).slack := by
  simp [Setting.delta, reference, Visit.activationSlack, Visit.slack]

theorem ref_expected :
    A.reference.expected = A.ν.nav A.θ (fun o => (A.V o).slack) := by
  rw [Setting.expected, funext A.ref_delta]

theorem unit (h : A.Positive) :
    A.ν.nav A.θ A.B + A.ν.nav A.θ A.slab + A.ν.nav A.θ A.endpoint +
      t.κ * A.ν.nav A.θ A.M = 1 := by
  rw [← SlabSlack.Law.nav_mul, ← SlabSlack.Law.nav_add, ← SlabSlack.Law.nav_add,
    ← SlabSlack.Law.nav_add]
  exact A.ν.nav_self h

end Frame

end
end SFM.LiveProgress
