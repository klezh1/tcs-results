module
public import SFM.PriceTransportErase

/-! # Activated blocks remain unchanged when null rows are erased. -/

@[expose] public section
namespace SFM.LiveProgress.Frame.Card
open Finset Slab InternalPrice SampleGrid PressureAssembly Interleave
noncomputable section

variable {α ι σ β Ω K : Type*} {W : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι} {A : Frame D r t Ω}
  [Fintype W] [DecidableEq W] [Fintype K] {s : Budget.Scale} {e : ℤ}

def onSupport (B : A.Windows W) (v : W → List ι) (l u : W → List (List ι))
    (P : LinearPlan A s K W) (hp : P.p = B.prob) (hb : P.Payment e)
    (he : ∀ o ∈ A.ν.support, ∀ k ∈ P.ls, 0 < P.p k → ∃ x y : List ι,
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
  blocks o a hs k hk ha := by
    obtain ⟨x, y, hx, hy⟩ := he o o.property k hk (BaseField.activation_positive P.p P.valid hs k ha)
    have hpre : (fun z => cover D.A (if a z then P.new o z else P.old o z)) =
        (fun z => cover D.A (P.old o z)) := by
      funext z
      split
      · exact PriceTransport.Path.cover_perm D.A (P.permute o z)
      · rfl
    exact ⟨x,y, (ite_eq_left ha).trans hx, by rw [hpre]; exact hy⟩

end
end SFM.LiveProgress.Frame.Card

namespace SFM.BaseField.Padding
open Finset Slab Interleave InternalPrice LiveProgress PressureAssembly
open scoped Classical
noncomputable section

variable {α ι W σ β Ω : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [Fintype W] [DecidableEq W] [DecidableEq α] [DecidableEq ι] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι} {s : Budget.Scale}
  {E : W → List ι} {P : W → Finset α}
  (U : Padding D.A E P D.order) (V : Frame D r t Ω)
  (H : Booked D.A E P s)

def prunedEntry (B : V.Windows W) (v : W → List ι) (left right : W → List (List ι))
    (hp : H.p = B.prob)
    {a : ℤ} (pay : (U.execute V H.prune).plan.Payment a)
    (he : ∀ w, ∃ x y : List ι,
      H.newOrder w = x ++ inserted (v w) (left w) (right w) ++ y ∧
      P w ∪ cover D.A x = B.pre w) :
    (Frame.Card.mk B v left right).Entry := by
  refine Frame.Card.onSupport B v left right (U.execute V H.prune).plan hp pay ?_
  intro o _ w _ hw
  obtain ⟨x,y,hx,hy⟩ := he w
  refine ⟨U.pre w ++ x,y ++ U.post w,?_,?_⟩
  · change padded U.pre H.prune.newOrder U.post w = _
    simp only [padded,H.new_eq hw,hx,List.append_assoc]
  · change Pieces.start D.A (padded U.pre E U.post) U.ls w ∪ cover D.A (U.pre w ++ x) = _
    rw [cover_append,← union_assoc,← U.at_start,hy]

end
end SFM.BaseField.Padding

namespace SFM.BaseField
open Finset Slab SlabSlack LiveProgress PressureAssembly Interleave
open LiveProgress.Frame
open scoped Classical
noncomputable section

variable {α ι W σ β Ω E : Type} [Fintype α] [Fintype ι] [Fintype σ]
    [DecidableEq α] [DecidableEq ι] [LinearOrder β]
    {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
    {V : Frame D r t Ω} {s : Budget.Scale} {Y : Tests E}
    {h : V.Positive} {L : ℝ}


variable {B Z : W → Type} [∀ w, Fintype (B w)] [∀ w, DecidableEq (B w)]
    [∀ w, Fintype (Z w)] {R : ∀ w, Scene α ι (B w) (Z w)}
    {l : W → List ι} {T : ∀ w, (R w).Design (l w)}
    {P : W → Finset α} {X : V.Windows W} {rep : ι → α}
    [Fintype W] [DecidableEq W]


namespace Booking
variable (S : Booking T X P s) (U : Padding D.A l P D.order) (H : S.Funding L)

def PrunedPriced (Y : Tests E) (h : V.Positive) :=
  ∀ (v : W → List ι) (hv : ∀ w, (T w).Allowed (v w)),
    ((S.pruned hv U).plan.setting (S.prunedPayment hv U H)).PriceTests s Y h

def prunedReceipt (hc : S.PrunedPriced U H Y h) (v : W → List ι) (a b : W → List (List ι))
    (hv : ∀ w, (T w).Allowed (inserted (v w) (a w) (b w))) :
    Receipt (Card.mk X v a b) s Y h L where
  entry := U.prunedEntry V (S.book (v := fun w => inserted (v w) (a w) (b w)) hv) X v a b
    rfl (S.prunedPayment hv U H) (fun w => ⟨_,_,rfl,S.predecessor w⟩)
  loss := S.prunedOrders hv U H
  prices := hc _ hv

theorem prunedPresent (hc : S.PrunedPriced U H Y h) (G : Deck T rep) :
    Presented (G.pair X) s Y h L := by
  intro i
  rcases i with ⟨τ,π,c⟩|⟨π,τ,c⟩
  · exact ⟨S.prunedReceipt U H hc (G.right.side.atoms τ)
      (fun w => (G.left.side.order π w).take (c w))
      (fun w => (G.left.side.order π w).drop (c w))
      (fun w => G.insert_left π τ w (List.take_append_drop _ _))⟩
  · exact ⟨S.prunedReceipt U H hc (G.left.side.atoms π)
      (fun w => (G.right.side.order τ w).take (c w))
      (fun w => (G.right.side.order τ w).drop (c w))
      (fun w => G.insert_right π τ w (List.take_append_drop _ _))⟩


end Booking
end
end SFM.BaseField
