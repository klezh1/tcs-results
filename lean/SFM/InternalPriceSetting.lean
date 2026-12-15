module

public import SFM.InternalPriceTiles
public import SFM.InternalPriceBundle
public import SFM.LiveProgressFrame
public import SFM.BaseFieldCaps

/-!
# Realizing a setting and its exchange draw from local reorderings

The candidate price vector is computed by scanning the activated order.
The only data needed to bound the signed change are upper estimates for
the local path charges. In particular no signed-mean representation,
feasibility of an unspecified lift, or existence of an appropriate
joint activation law is a premise of the construction.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack LiveProgress BaseField
open scoped Classical
noncomputable section

universe uk uv ui uz

variable {α ι σ β Ω W : Type*} {K : Type uk}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {q : Scale ι}
  [Fintype K] [Fintype W] [DecidableEq W]
  (A : Frame D r q Ω) (s : Budget.Scale)

/-- Geometric data for a family of disjoint windows. A local path and
a valid upper estimate must be specified on every row. Only comparison
of the resulting cap to the common budget is restricted to good rows. -/
structure RoutePlan (K W : Type*) [Fintype K] [Fintype W] [DecidableEq W] where
  ls : List W
  nodup : ls.Nodup
  full : ls.toFinset = univ
  p : W → ℝ
  valid : ∀ w, 0 ≤ p w ∧ p w ≤ 1
  old : Ω → W → List ι
  new : Ω → W → List ι
  path : Ω → W → List K
  sites : Ω → K → Site α
  origin : ∀ o, ls.flatMap (old o) = D.order
  tiles : ∀ o, Tiles (old o) (new o) (path o) D.A (sites o) ∅ ls
  dist : Ω → K → ℝ
  d : Ω → ℝ
  floor : ∀ o, s.p (-32000321) ≤ d o
  length : ∀ o k, d o ≤ dist o k
  L : Ω → W → ℝ
  cost : ∀ o w, routeCost (sites o) (A.V o).f (dist o) (path o w) ≤ L o w

namespace RoutePlan

variable {A s} (P : RoutePlan A s K W)

def order (o : Ω) := applied (P.old o) (P.new o) P.ls
def route (o : Ω) := active P.ls (P.path o)
def μ := activations P.p P.valid
def total (o : Ω) := ∑ w, P.p w * P.L o w

theorem routed (o : Ω) (a : W → Bool) :
    Route D.A (P.sites o) D.order (P.order o a) (P.route o a) := by
  rw [← P.origin o]
  exact (P.tiles o).route a

theorem perm (o : Ω) (a : W → Bool) : (P.order o a).Perm D.order :=
  (P.routed o a).perm.symm

def prices (o : Ω) (a : W → Bool) :=
  coefficient D.A r (A.V o).f (P.order o a)

theorem lift (o : Ω) (a : W → Bool) :
    IsLift D.A r (A.V o).f (P.prices o a) ∅ (P.order o a) := by
  have hp := Competitor.partition_of_perm D (P.perm o a)
  obtain ⟨b, hb⟩ := exists_lift D.A r (A.V o).f ∅ (hp.pairwise D.A)
  exact lift_congr D.A r hb (fun x _ => coordinate_eq r D (P.perm o a) hb x)

theorem tariff (o : Ω) :
    Tariff (P.sites o) (A.V o).f P.μ (P.route o) (P.dist o) (P.d o) (P.total o) :=
  independent_tariff _ _ _ P.ls (P.path o) P.p P.nodup P.full P.valid
    (A.V o).submodular ((s.positive _).trans_le (P.floor o)) (P.length o)
      (P.L o) (P.cost o) le_rfl

def batches (o : Ω) := (P.tariff o).batch

def MeasuredBound := ∀ o ∈ A.ν.support, P.total o ≤ s.p 66 * A.B o

theorem measured_of_scores
    (M J a : Ω → W → ℝ) (C U : Ω → ℝ)
    (hs : ∀ o ∈ A.ν.support,
      Scores s P.p (M o) (P.L o) (J o) (a o) (C o) (U o) (A.B o)) :
    P.MeasuredBound :=
  fun o ho => (hs o ho).cap

theorem scalar (hb : P.MeasuredBound) (o : Ω) (ho : o ∈ A.ν.support) :
    P.total o / P.d o ≤ s.p 32000387 * A.B o :=
  Scores.scalar_bound (A.nonneg o ho) (P.floor o) (hb o ho)

def setting (hb : P.MeasuredBound) : A.Setting (W → Bool) where
  μ := P.μ
  π := P.order
  b := P.prices
  orders o _ a _ := P.perm o a
  prices o _ a _ := P.lift o a
  R := s.p 32000387
  R_nonneg := s.nn _
  signed o ho := (P.tariff o).signed r (A.V o) (P.order o) (P.prices o)
    (fun j _ => P.perm o j) (fun j _ => P.lift o j) (fun j _ => P.routed o j)
    (P.scalar hb o ho)

variable {V : Type uv} {I : Type ui} {E : Type*} {Z : I → Type uz} [Fintype Ω] [Fintype V] [Fintype I]
  [∀ i, Fintype (Z i)] {π : Resample.Law Ω} {G : Ω → Prop} {X : V → Ω → Bool}
  {label : α → V} {R : Movement.Records Ω I Z} {n : ℕ} {b : ℝ}
  {T : Tests E} {e₀ e₁ : E}

theorem tests (hb : P.MeasuredBound) (ha : A.Positive)
    (C : Source ((P.setting hb).family ha) s π G X label R n)
    (B₀ : Emission (reference ((P.setting hb).family ha)))
    (B₁ : Emission (exchange ((P.setting hb).family ha) P.batches))
    (F₀ : Experiment C B₀ T b e₀) (F₁ : Experiment C B₁ T b e₁)
    (hp : 0 < b) :
    InternalTests.{_, _, _, _, _, _, _, uk, uz, uv, ui} s T ((P.setting hb).family ha) :=
  .run (V := V) (L := I) (K := K) (Z := Z) C B₀ P.batches B₁ F₀ F₁ hp P.route (fun o _ j _ => P.routed o j)
    (fun o _ => (P.tariff o).balance)
    (fun o ho k => ((P.tariff o).scalar k).trans (P.scalar hb o ho))

end RoutePlan

end
end SFM.InternalPrice
