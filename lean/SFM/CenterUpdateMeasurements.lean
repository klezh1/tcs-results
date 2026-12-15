module

public import SFM.CenterUpdateLeader
public import SFM.CenterUpdateFrame
public import SFM.LiveProgressGround
public import SFM.RestrictionAuditRows

/-!
# Retained measurements on the projected layout

The old slab's representative agreement need only hold on the
birth test at its old, paid incumbent. Transfer to the current
incumbent uses the address and representative identities. For prior
rows of zero weight the hidden predicate need not imply agreement
of the public replies. The retained frame uses the trimmed support.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection
open Finset Slab SlabSlack Kernels FiniteMenu RestrictionAudit Interleave FilterTail
open LiveProgress
open scoped Classical
noncomputable section

variable {L Ω β : Type} [Fintype L] [Fintype Ω] [LinearOrder β] {s : Budget.Scale}
    {n : ℕ} {g : Ground n} {A : RestrictionAudit.Epoch g Ω}
    {E : Host.Epoch s n (Index g.size) L Ω} {R T : E.Row} {Z : Finset (Index g.size)}
    {W : E.Watch R T Z} (J : Projection W A.live)
    {ν : Law Ω} {f : Ω → Finset (Fin n) → ℝ} {K : Finset (Form (Finset (Fin n)))}
    {l : List (Finset (Fin n))}
    (H : Site.Reached ν f K l A.restriction J.active.layout)
    (r : Fin A.live.size ↪ β) (t : Scale J.active.Index)

def readings {m : ℕ} (hm : ∀ z, (J.old.layout.region z).card ≤ m)
    (B M : Ω → ℝ) (N : ℕ) (hn : ∀ o ∈ ν.support, 0 ≤ B o)
    (hM : ∀ o ∈ ν.support, Transport.W t.cost (balanced (H.site.visit r o).g) ≤ M o)
    {U : Finset (Fin n)} (hu : U ∈ l)
    (hfew : ∀ o ∈ ν.support,
      (below (values (birthLabels g.labels J.old.layout hm) (f o)) (f o U)).card ≤ N)
    (hgood : ∀ o ∈ ν.support,
      ∀ z ∈ below (values (birthLabels g.labels J.old.layout hm) (f o)) (f o U),
        ∀ i ∈ J.old.layout.region z,
          Posterior.bit (designated (f o)) (g.rep i) =
            Posterior.bit (designated (f o)) (g.rep (J.old.layout.rep i))) :
    H.site.Measurements r t := by
  refine H.from_birth r t B M N hn hM (birthLabels g.labels J.old.layout hm)
    (back W) (J.preserved g.labels hm) hu hfew ?_
  intro o ho z hz i hi
  change Posterior.bit _ (g.rep (A.live.rep i)) =
    Posterior.bit _ (g.rep (A.live.rep (J.active.layout.rep i)))
  rw [J.rep_eq hi]
  exact hgood o ho _ hz _ ((J.region z) ▸ mem_image_of_mem _ hi)

theorem on_rows (D : H.site.Measurements r t)
    (hw : ν = supported W.current.now.law W.current.now.G W.current.now.zpos)
    (hx : ∀ i o, W.current.now.X (.inr i) o =
      bits (fun a => designated (f a)) (.inr (g.rep i)) o) : J.active.OnRows D.frame := by
  refine ⟨trim_pos _ _ W.current.now.zpos,hw,?_⟩
  intro i o ho
  change i ∈ (H.site.visit r o).X ↔ W.current.now.X (.inr (A.live.rep i)) o = true
  rw [H.site.visit_at r o ho,hx]
  change i ∈ A.restriction.project (designated (f o)) ↔
    decide (g.rep (A.live.rep i) ∈ designated (f o)) = true
  exact (A.restriction.mem_project (designated (f o)) i).trans (decide_eq_true_iff).symm

end
end SFM.CenterUpdate.Host.Epoch.Projection
