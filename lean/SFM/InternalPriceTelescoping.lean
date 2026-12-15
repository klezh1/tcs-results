module

public import SFM.InternalPricePath

/-!
# Linear telescoping at the actual predecessors

Some windows use several overlapping local interleavings. Their
lifted changes add by the rectangle identity, although concatenating
their instructions need not produce permutations of the whole list.
For pricing it is the identity for every lifted coordinate that is
required. A literal global route implies this identity as a special case.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack
open scoped Classical
noncomputable section

variable {α ι σ β Ω K J : Type*}
  [Fintype α] [DecidableEq α] [Fintype K] [LinearOrder β]
  (r : α ↪ β) (f : Finset α → ℝ) (S : K → Site α)
  (l : List K) (b v : α → ℝ)

def Telescopes : Prop :=
  ∀ x, ∑ k, visits l k * (S k).change r f x = b x - v x

variable [Fintype ι] [DecidableEq ι] {D : Layout α ι σ}

theorem telescope_route (t : Visit D r) {u : List ι} (h : Route D.A S D.order u l)
    (hp : u.Perm D.order) (hb : IsLift D.A r t.f b ∅ u) :
    Telescopes r t.f S l b t.b := by
  intro x
  rw [telescope D.A r t.f h, coordinate_eq r D hp hb, coordinate_eq r D (.refl _) t.lift]

omit [Fintype ι] [DecidableEq ι] in
theorem telescoping_mean (B : Batch α K) (hf : IsSubmodular f)
    (μ : SlabSlack.Law J) (p : J → α → ℝ) (path : J → List K)
    (ht : ∀ j ∈ μ.support, Telescopes r f B.sites (path j) (p j) v)
    (hbal : Balanced B f μ path) : B.mean r f = μ.vector p - v := by
  funext x
  rw [location_mean r B hf μ path hbal]
  calc
    _ = μ.mean (fun j => p j x - v x) := by
      exact sum_congr rfl fun j hj => congrArg (μ.prob j * ·) (ht j hj x)
    _ = _ := by
      simp only [SlabSlack.Law.mean, mul_sub, sum_sub_distrib, ← sum_mul, μ.mass, one_mul,
        Pi.sub_apply, SlabSlack.Law.vector, average]

variable [Fintype σ] {q : Scale ι}

theorem telescoping_exchange (H : Family D r q Ω J) (B : Ω → Batch α K)
    (route : Ω → J → List K)
    (ht : ∀ o ∈ H.ν.support, ∀ j ∈ H.μ.support, Telescopes r (H.V o).f (B o).sites
      (route o j) (H.b o j) (H.V o).b)
    (h : ∀ o ∈ H.ν.support, Balanced (B o) (H.V o).f H.μ (route o))
    (hc : ∀ o ∈ H.ν.support, ∀ j, |(B o).scalar j| ≤ H.R * H.B o) :
    (exchange H B).Spec H.θ H.changePrice (priceCap H) :=
  exchange_spec r H B (fun o ho => telescoping_mean r (H.V o).f (H.V o).b (B o)
    (H.V o).submodular H.μ (H.b o) (route o) (ht o ho) (h o ho)) hc

end
end SFM.InternalPrice
