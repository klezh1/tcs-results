module

public import SFM.CenterUpdateFile
public import SFM.SlabLocalCertified
public import SFM.InformationCostExclusion

/-!
# From a certified live file to the priced site

The work file stores a single sampled incumbent and the paid width
forms for the birth partition. The ordinary exclusion test and the
repaired threshold cuts suffice for a full site and its retained rows.
-/

@[expose] public section
namespace SFM.Prior.Control.Center
open Finset RestrictionAudit Slab SlabSlack LiveProgress Interleave
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (Projection mesh)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι β : Type} [Fintype ι] [LinearOrder β] {g : Ground n} {s : Budget.Scale}
    {G : Grid s n} {C : Ground n → Type} {π : Input n ι} {u : Desk T G ι C}
    {hu : u.positive} {b : ℕ} {E : Epoch g ι} {f : File s G ι C g}
    (P : Center π u hu b E f) {M : FiniteMenu.Global n}

def Thresholds := ∀ t ∈ levels P.projection.active.layout,
  expand E.restriction.labels (P.projection.active.layout.cut t) ∈ u.paid

theorem thresholds {K : Type} (x : Repair.Layout (Fin g.size) K)
    (hx : x.pos = P.anchor.screen.position)
    (hp : Repair.cuts (expand g.labels ∅) (Projection.blocks g.labels)
      (Repair.Dyadic.size (mesh s)) x ⊆ u.paid.toFinset) : P.Thresholds :=
  fun _ ht => List.mem_toFinset.mp (hp (P.projection.threshold g.labels x hx ht))

variable (h : f.Certified M π b u)
    (reply : LiveProgress.Reply P.law (fun i => (π.sample i).val) M.target u.paid)
    (hc : P.Thresholds)

def reached (h : f.Certified M π b u)
    (reply : LiveProgress.Reply P.law (fun i => (π.sample i).val) M.target u.paid)
    (hc : P.Thresholds) :
    Site.Reached P.law (fun i => (π.sample i).val) M.target u.paid
      E.restriction P.projection.active.layout :=
  P.projection.reached h.paid (fun i hi => h.good i ((P.kept i).mp hi).2)
    reply (fun i _ => (π.sample i).property) P.retains hc

theorem width_eq (i : ι) (z : P.anchor.screen.current.Survivor) :
    (P.reached h reply hc).L i z =
      ((f.stored π b h.opened).width (Projection.back P.anchor.screen z)).eval (π.sample i).val :=
  rfl

variable (r : Fin E.live.size ↪ β) (t : Scale P.projection.active.Index)

def measurements (hs : f.Screened π b E) (hp : ¬f.pending)
    (B D : ι → ℝ) (hn : ∀ i ∈ P.law.support, 0 ≤ B i)
    (hd : ∀ i ∈ P.law.support,
      Transport.W t.cost (balanced ((P.reached h reply hc).site.visit r i).g) ≤ D i) :
    (P.reached h reply hc).site.Measurements r t :=
  P.projection.measurements (M := M) (D := f.stored π b h.opened)
    (P.reached h reply hc) r t (fun i hi => h.good i ((P.kept i).mp hi).2)
    B D hn hd h.paid.sampled (fun _ _ => le_rfl)
    (fun i hi => hs h.opened hp i ((P.kept i).mp hi).1)

theorem on_rows (V : (P.reached h reply hc).site.Measurements r t) :
    P.projection.active.OnRows V.frame :=
  P.projection.on_rows (P.reached h reply hc) r t V rfl (fun _ _ => rfl)

end
end SFM.Prior.Control.Center
