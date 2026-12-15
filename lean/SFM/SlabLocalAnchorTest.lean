module

public import SFM.SlabLocalAnchor
public import SFM.InternalPricePaid

/-!
# The intra-slab test after maintenance

This statement uses the stored birth record at the controller node.
The slots, width forms, separation and ordinary information records are
derived here. The charge of an available test is independent of whether
it wins against the other tests in the common finite menu.
-/

@[expose] public section
namespace SFM.Prior.Control.Registers.Anchor
open Finset Budget RestrictionAudit SlabLocal LiveProgress
open CenterUpdate.Host.Epoch.Projection (back)
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T a b : ℕ} {Ω : Type} [Fintype Ω] {s : Scale} {G : Grid s n}
    {H : Ground n → Type} {g : Ground n} {E : Epoch g Ω}
    {M : FiniteMenu.Global n} {x : Ω → {f : SetAt n → ℝ // IsSubmodular f}}
    {u : Node T Ω H} {hu : u.positive} {R : Registers s G Ω g}
    {ha : (R.visit a (u.rows hu) E).Good (fun i => designated (x i).val) b}
    (P : R.Anchor (fun i => designated (x i).val) b a (u.rows hu) E ha)
    (hv : E.Valid (fun i => designated (x i).val) (u.rows hu).p)
    (stable : E.Stable (fun i => designated (x i).val) (u.rows hu) s)
    {β : Type} [LinearOrder β] {r : Fin E.restriction.size ↪ β}
    {t : Slab.Scale (P.project hv stable).active.Index}
    (L : Site.Reached (supported (u.rows hu) E.keep (E.retained_pos _ s ha.live.mass))
      (fun i => (x i).val) M.target u.paid E.restriction (P.project hv stable).active.layout)
    (V : L.site.Measurements r t)

theorem slab_test (B : Type) [Fintype B] {d : H g}
    (ht : a ≤ T) (hd : dated a u) (hb : b < T) (hm : Remembered u)
    (hs : u.data.stage = .work g b E d)
    (large : 1024 ≤ s.p 1) (hlo : s.p (-31999681) ≤ t.w) (hhi : t.w ≤ 2*s.p (-31999680))
    {D : Stored n (R.frozen.epoch (fun i => designated (x i).val) b ha.opened).initial.Survivor}
    (known : D.Known M g.labels (P.project hv stable).old.layout u.paid)
    (good : ∀ i ∈ V.frame.ν.support, D.Good g.labels (P.project hv stable).old.layout s
      ((P.project hv stable).naming.size g) (x i).val)
    (hL : ∀ i ∈ V.frame.ν.support, ∀ z,
      (D.width (back P.screen z)).eval (x i).val = L.L i z)
    (paid : V.frame.PaidTerms M (fun i => (x i).val) u.paid)
    (h : V.frame.Positive) :
    V.frame.SlabTest s (testsAt M x B s u hu) := by
  let J := P.project hv stable
  have hθ := paid.theta_decisions (ha.opened.hn.trans M.ground_le)
  refine slab_at_node M x B s u hu E ha.live.mass L V ht hd hb hm hs stable
    ha.opened.scale P.slab_count large hlo hhi J.active.slab_labels (P.slab_separation hv stable)
    (fun z => D.width (back P.screen z)) (fun z => known.measured _) (fun z => known.paid _)
    ?_ hθ h
  intro i hi
  refine ⟨?_,hL i hi⟩
  have he : L.L i = D.valuesAt (x i).val ∘ back P.screen :=
    funext fun z => (hL i hi z).symm
  rw [he]
  exact J.calibrated g.labels (good i hi).calibrated

end
end SFM.Prior.Control.Registers.Anchor
