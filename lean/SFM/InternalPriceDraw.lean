module

public import SFM.SlabSignals
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi

/-!
# Finite readings for the two internal price experiments

A draw retains the outcome of each stage. Its vector is still in price
units. The scale is frozen before the experiment. A transcript may contain
any further finite information, but it must resolve the prescribed grid
comparisons on the completed reading. The exact reading need not be public.
-/

@[expose] public section

namespace SFM.InternalPrice

open Finset Slab SlabSlack Posterior
open scoped Classical

noncomputable section

variable {Ω I K T : Type*} {ν : Law Ω}

/-- A finite experiment on each possible input. -/
structure Draw (ν : Law Ω) (I K : Type*) [Fintype K] where
  prob : Ω → K → ℝ
  nonneg : ∀ o ∈ ν.support, ∀ j, 0 ≤ prob o j
  total : ∀ o ∈ ν.support, ∑ j, prob o j = 1
  price : Ω → K → I → ℝ

namespace Draw

variable [Fintype K] (Z : Draw ν I K) (θ : Ω → ℝ)

def mean (o : Ω) (i : I) := ∑ j, Z.prob o j * Z.price o j i

def reading (o : Ω) (j : K) (i : I) := Z.price o j i / θ o

def signal (record : Ω → K → ℕ) : Signal ν I where
  n := Fintype.card K
  prob o t := Z.prob o ((Fintype.equivFin K).symm t)
  nonneg o ho _ := Z.nonneg o ho _
  total o ho := ((Fintype.equivFin K).symm.sum_comp (Z.prob o)).trans (Z.total o ho)
  record o t := record o ((Fintype.equivFin K).symm t)
  reading o t := Z.reading θ o ((Fintype.equivFin K).symm t)

theorem signal_mean (record : Ω → K → ℕ) (o : Ω) (i : I) :
    (Z.signal θ record).moment o i = Z.mean o i / θ o := by
  unfold Signal.moment signal mean
  simp only [reading, ← mul_div_assoc, ← sum_div]
  rw [(Fintype.equivFin K).symm.sum_comp (fun j => Z.prob o j * Z.price o j i)]

variable [Fintype I]

/-- Bounds concern unscaled prices. Dividing is delayed until the whole
sample is known, even if some selected price is negative. -/
structure Spec (target : Ω → I → ℝ) (C : ℝ) : Prop where
  exactMean : ∀ o ∈ ν.support, Z.mean o = target o
  bound : ∀ o ∈ ν.support, ∀ j, 0 < Z.prob o j → Slab.norm (Z.price o j) univ ≤ C * θ o

/-- The grid covers the interval from `a` to `a + m * δ`. -/
structure Grid (C : ℝ) where
  a : ℝ
  δ : ℝ
  m : ℕ
  positive : 0 ≤ δ
  lo : a ≤ -C
  hi : C ≤ a + m * δ

variable {C : ℝ} {target : Ω → I → ℝ}

def Resolves (g : Grid C) (record : Ω → K → ℕ) : Prop :=
  ∀ o ∈ ν.support, ∀ u ∈ ν.support, ∀ j k, 0 < Z.prob o j → 0 < Z.prob u k →
    record o j = record u k → ∀ i, ∀ l : ℕ, l ≤ g.m →
      (Z.price o j i - (g.a + l * g.δ) * θ o ≤ 0 ↔
        Z.price u k i - (g.a + l * g.δ) * θ u ≤ 0)

/-- A concrete finite encoding for additional transcript information and
the finite list of threshold signs. It uses no exact ratio as a label. -/
def gridRecord [Fintype T] (g : Grid C) (trail : Ω → K → T) (o : Ω) (j : K) : ℕ :=
  (Fintype.equivFin (T × (I → Fin (g.m + 1) → Bool))
    (trail o j, fun i l => decide (Z.price o j i - (g.a + (l.val : ℝ) * g.δ) * θ o ≤ 0))).val

theorem grid_resolves [Fintype T] (g : Grid C) (trail : Ω → K → T) :
    Z.Resolves θ g (Z.gridRecord θ g trail) := by
  intro o _ u _ j k _ _ he i l hl
  have h := (Fintype.equivFin (T × (I → Fin (g.m + 1) → Bool))).injective (Fin.ext he)
  have h' := congrFun (congrFun (Prod.mk.inj h).2 i) ⟨l, Nat.lt_succ_of_le hl⟩
  simpa only [decide_eq_decide] using h'

theorem Spec.signal_cap (h : Z.Spec θ target C) (hθ : ∀ o ∈ ν.support, 0 < θ o)
    (record : Ω → K → ℕ) (x : (Z.signal θ record).State)
    (hx : 0 < (Z.signal θ record).joint.p x) :
    Slab.norm ((Z.signal θ record).sample x) univ ≤ C := by
  let j := (Fintype.equivFin K).symm x.2
  have hp : 0 < Z.prob x.1 j := pos_of_mul_pos_right hx (ν.nonneg _ x.1.property)
  change (∑ i, |Z.price x.1 j i / θ x.1|) ≤ C
  simp only [abs_div, abs_of_pos (hθ x.1 x.1.property), ← sum_div]
  exact (div_le_iff₀ (hθ _ x.1.property)).mpr (h.bound _ x.1.property _ hp)

theorem Spec.signal_precision (h : Z.Spec θ target C)
    (hθ : ∀ o ∈ ν.support, 0 < θ o) {g : Grid C} {record : Ω → K → ℕ}
    (hr : Z.Resolves θ g record) :
    (Z.signal θ record).Precise (Fintype.card I * g.δ) := by
  have bounds (o) (ho : o ∈ ν.support) (k) (hk : 0 < Z.prob o k) (i) :
      g.a * θ o ≤ Z.price o k i ∧ Z.price o k i ≤ (g.a + g.m * g.δ) * θ o := by
    have hb : |Z.price o k i| ≤ C * θ o :=
      (single_le_sum (f := fun t => |Z.price o k t|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
        (h.bound o ho k hk)
    have hl := mul_le_mul_of_nonneg_right g.lo (hθ o ho).le
    rw [neg_mul] at hl
    exact ⟨hl.trans (abs_le.mp hb).1, (abs_le.mp hb).2.trans
      (mul_le_mul_of_nonneg_right g.hi (hθ o ho).le)⟩
  intro x y hx hy he
  let j := (Fintype.equivFin K).symm x.2
  let k := (Fintype.equivFin K).symm y.2
  have hj : 0 < Z.prob x.1 j := pos_of_mul_pos_right hx (ν.nonneg _ x.1.property)
  have hk : 0 < Z.prob y.1 k := pos_of_mul_pos_right hy (ν.nonneg _ y.1.property)
  calc
    _ ≤ ∑ _i : I, g.δ := by
      refine sum_le_sum fun i _ => ?_
      have hu := bounds _ x.1.property _ hj i
      have hv := bounds _ y.1.property _ hk i
      exact Resample.ratio_grid (hθ _ x.1.property) (hθ _ y.1.property) g.positive g.m
        hu.1 hv.1 hu.2 hv.2 (hr _ x.1.property _ y.1.property j k hj hk he i)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end Draw

end
end SFM.InternalPrice
