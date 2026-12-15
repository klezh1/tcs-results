module

public import SFM.LiveProgressPrices

/-!
# The common maximum and the decision at positive scale

The maximum takes settings, not worlds, as its indices. In each setting
the activation average is inside the posterior mean. Empty lists of
additional settings are allowed. The reference and floor always occur.
-/

@[expose] public section
namespace SFM.LiveProgress

open Finset Slab SlabSlack
open scoped Classical
noncomputable section

variable {α ι σ β Ω I F E : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}

namespace Frame

variable (A : Frame D r t Ω) (s : Budget.Scale)
  [Fintype I] {J : I → Type*} (S : ∀ i, A.Setting (J i))

def values : Finset ℝ :=
  insert (s.p (-640000000)) (insert A.reference.expected (univ.image (fun i => (S i).expected)))

def maximum : ℝ := (A.values s S).max' (insert_nonempty _ _)

theorem floor_le : s.p (-640000000) ≤ A.maximum s S :=
  (A.values s S).le_max' _ (mem_insert_self _ _)

theorem maximum_pos : 0 < A.maximum s S :=
  (s.positive _).trans_le (A.floor_le s S)

theorem reference_le : A.ν.nav A.θ (fun o => (A.V o).slack) ≤ A.maximum s S := by
  rw [← A.ref_expected]
  exact (A.values s S).le_max' _ (mem_insert_of_mem (mem_insert_self _ _))

theorem setting_le (i : I) : (S i).expected ≤ A.maximum s S :=
  (A.values s S).le_max' _ (mem_insert_of_mem
    (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))))

theorem max_le {z : ℝ} (hf : s.p (-640000000) ≤ z) (hr : A.reference.expected ≤ z)
    (hs : ∀ i, (S i).expected ≤ z) : A.maximum s S ≤ z := by
  refine Finset.max'_le _ _ _ ?_
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact hf
  rcases mem_insert.mp hx with rfl | hx
  · exact hr
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact hs i

/-- All normalized charges refer to the same retained posterior, the same
denominator at each world and the original reference order. -/
def charges (h : A.Positive) (J₀ : Ω → ℝ) (hJ : ∀ o ∈ A.ν.support, 0 ≤ J₀ o) :
    Budget.Charges where
  slack := A.maximum s S
  slab := A.ν.nav A.θ A.slab
  base := A.ν.nav A.θ J₀
  exchange := A.ν.nav A.θ A.B
  endpoint := A.ν.nav A.θ A.endpoint
  transport := t.κ * A.ν.nav A.θ A.T
  cap := t.κ * A.ν.nav A.θ A.M
  slack_nn := (A.maximum_pos s S).le
  slab_nn := A.ν.nav_nonneg h fun o _ => A.slab_nn o
  base_nn := A.ν.nav_nonneg h hJ
  exchange_nn := A.ν.nav_nonneg h A.nonneg
  endpoint_nn := A.ν.nav_nonneg h fun o _ => A.endpoint_nn o
  transport_nn := mul_nonneg t.κ_pos.le (A.ν.nav_nonneg h fun o _ => A.T_nn o)
  cap_nn := mul_nonneg t.κ_pos.le (A.ν.nav_nonneg h A.M_nn)
  total := A.unit h

variable [Fintype F] [Nonempty F] [DecidableEq F]
  (h : A.Positive) (G : Geometry D t A.p F)

theorem maximum_le (R : A.reference.Readings s h G)
    (Z : ∀ i, (S i).Readings s h G) : A.maximum s S ≤ A.upper s :=
  A.max_le s S (A.floor_le_upper s h)
    (A.reference.expected_le s h G R) (fun i => (S i).expected_le s h G (Z i))

/-- A local incompatibility. The three separate pressure estimates on
the right are for this same family of settings, evaluated at its actual
maximum. Neither the unit decomposition nor a slack upper bound is assumed. -/
theorem incompatible (hcost : ∀ i j, t.cost i j ≤ G.cost i j) (hc : A.Calibration s)
    (R : A.reference.Readings s h G) (Z : ∀ i, (S i).Readings s h G)
    (J₀ : Ω → ℝ) (hJ : ∀ o ∈ A.ν.support, 0 ≤ J₀ o)
    (hslab : A.ν.nav A.θ A.slab ≤ s.p (-255679) * A.maximum s S)
    (hbase : A.ν.nav A.θ J₀ ≤ s.p (-127) * A.maximum s S + s.p (-319) * A.ν.nav A.θ A.slab)
    (hsparse : A.ν.nav A.θ A.B ≤ A.ν.nav A.θ J₀ + s.p (-7) * A.maximum s S) :
    False :=
  Budget.no_stagnation (s := s) (v := A.charges s S h J₀ hJ)
    ⟨hslab, hbase, hsparse, A.maximum_le s S h G R Z, A.reserve_le s h G hcost R,
      A.cap_le s h hc⟩

end Frame

end
end SFM.LiveProgress
