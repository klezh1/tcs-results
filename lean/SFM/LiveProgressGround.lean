module

public import SFM.LiveProgressSite
public import SFM.RestrictionAuditGround
public import SFM.RestrictionAuditPadding

/-!
# Designated minimizers and surviving birth tests

At all checked restrictions the hidden minimizer is obtained by
projecting one original designated set. The tail and representative
agreement for today's slab are deduced from the original, padded birth
test and the fact that the old paid incumbent remains available.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab SlabSlack Kernels FiniteMenu RestrictionAudit Interleave FilterTail
open scoped Classical
noncomputable section

variable {n m : ℕ} {ι σ σ₀ β : Type} {Ω : Type*}
  [Fintype ι] [Fintype σ] [DecidableEq ι] [LinearOrder β]
  {ν : Law Ω} {f : Ω → Finset (Fin n) → ℝ} {K : Finset (Form (Finset (Fin n)))}
  {l : List (Finset (Fin n))} {g : Ground n} {D : Layout (Fin g.size) ι σ}

namespace Site

structure Reached (ν : Law Ω) (f : Ω → Finset (Fin n) → ℝ)
    (K : Finset (Form (Finset (Fin n)))) (l : List (Finset (Fin n)))
    (g : Ground n) (D : Layout (Fin g.size) ι σ) where
  reply : Reply ν f K l
  comparisons : differences (Finset (Fin n)) ⊆ K
  legal : ∀ o ∈ ν.support, IsSubmodular (f o)
  valid : ∀ o ∈ ν.support, Retains g.labels (designated (f o))
  paid : ∀ U ∈ needed D g.labels, U ∈ l
  L : Ω → σ → ℝ
  widths : ∀ o ∈ ν.support, ∀ z S T, Cut D.A (D.atoms z) S T →
    mass (f o) (expand g.labels (D.start z)) (active g.labels S) (active g.labels T) ≤ L o z

namespace Reached
variable (H : Reached ν f K l g D)

def site : Site ν f K l g.labels D where
  reply := H.reply
  comparisons := H.comparisons
  legal := H.legal
  X o := g.project (designated (f o))
  minimum o ho := by rw [g.retained (H.valid o ho)]; exact designated_minimum _
  paid := H.paid
  L := H.L
  widths := H.widths

theorem bit_eq (o : Ω) (i : Fin g.size) :
    Posterior.bit (H.site.X o) i =
      Posterior.bit (designated (f o)) (g.rep i) := by
  change Posterior.bit (g.project (designated (f o))) i = _
  simp [Posterior.bit]

variable (r : Fin g.size ↪ β) [Fintype σ₀]

def from_birth (t : Scale ι) (B M : Ω → ℝ) (N : ℕ)
    (hn : ∀ o ∈ ν.support, 0 ≤ B o)
    (hM : ∀ o ∈ ν.support, Transport.W t.cost (balanced (H.site.visit r o).g) ≤ M o)
    (old : σ₀ → Labels (Fin n) (Fin m)) (back : σ ↪ σ₀)
    (hp : Preserved old back g.labels D)
    {U : Finset (Fin n)} (hu : U ∈ l)
    (hfew : ∀ o ∈ ν.support, (below (values old (f o)) (f o U)).card ≤ N)
    (hgood : ∀ o ∈ ν.support, ∀ z, back z ∈ below (values old (f o)) (f o U) →
      ∀ i ∈ D.region z,
        Posterior.bit (designated (f o)) (g.rep i) =
          Posterior.bit (designated (f o)) (g.rep (D.rep i))) :
    H.site.Measurements r t where
  B := B
  M := M
  N := N
  nonneg := hn
  calibrated := hM
  retained := by
    intro o ho z hz i hi
    rw [← H.site.low_eq r o ho, H.site.visit_at r o ho] at hz
    rw [H.bit_eq, H.bit_eq]
    exact hgood o ho z (still_low r (H.site.readings o ho) old back hp hu hz) i hi
  tail := by
    intro o ho
    rw [← H.site.low_eq r o ho, H.site.visit_at r o ho]
    exact (still_few r (H.site.readings o ho) old back hp hu).trans (hfew o ho)

end Reached
end Site
end
end SFM.LiveProgress
