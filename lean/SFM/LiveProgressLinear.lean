module

public import SFM.LiveProgressRoutes
public import SFM.InternalPriceLinear
public import SFM.PriceTransportPath

/-!
# Insertion catalog for the linear exchange construction

Permutation invariance of each preceding block fixes the prefix
of a selected insertion, including when its ledger has no single
global path.
-/

@[expose] public section
namespace SFM.LiveProgress.Frame.Card
open Finset Slab InternalPrice SampleGrid PressureAssembly Interleave
noncomputable section

variable {α ι σ β Ω K : Type*} {W : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι} {A : Frame D r t Ω}
  [Fintype W] [DecidableEq W] [Fintype K] {s : Budget.Scale} {e : ℤ}

def linear (B : A.Windows W) (v : W → List ι) (l u : W → List (List ι))
    (P : LinearPlan A s K W) (hp : P.p = B.prob) (hb : P.Payment e)
    (he : ∀ o ∈ A.ν.support, ∀ k ∈ P.ls, ∃ x y : List ι,
      P.new o k = x ++ inserted (v k) (l k) (u k) ++ y ∧
      before (fun z => cover D.A (P.old o z)) P.ls k ∪ cover D.A x = B.pre k) :
    (Card.mk B v l u).Entry where
  setting := P.setting hb
  order := P.ls
  nodup := P.nodup
  full := P.full
  active k _ := (BaseField.activation_marginal P.p P.valid k).trans (congrFun hp k)
  pieces o a k := if a k then P.new o k else P.old o k
  whole o a _ := by rw [← List.flatMap_def]; rfl
  blocks o a _ k hk ha := by
    obtain ⟨x, y, hx, hy⟩ := he o o.property k hk
    have hpre : (fun z => cover D.A (if a z then P.new o z else P.old o z)) =
        (fun z => cover D.A (P.old o z)) := by
      funext z
      split
      · exact PriceTransport.Path.cover_perm D.A (P.permute o z)
      · rfl
    exact ⟨x,y, (ite_eq_left ha).trans hx, by rw [hpre]; exact hy⟩

end
end SFM.LiveProgress.Frame.Card
