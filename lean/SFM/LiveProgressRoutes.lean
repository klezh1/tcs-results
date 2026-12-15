module

public import SFM.LiveProgressPlacement
public import SFM.InternalPriceLoss

/-!
# Interleaving placements from the actual exchange routes

An activated window can change its permutation. Its ground set at
every boundary is unchanged, as the local route witnesses. This lets
the activation proof use the prefix of the reference order. It does
not need a separate prefix argument for each activation pattern.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab InternalPrice SampleGrid PressureAssembly Interleave
noncomputable section

variable {α ι K W : Type*} [DecidableEq α] [DecidableEq W] {U : ι → Finset α}
  {old new : W → List ι} {path : W → List K} {ls : List W}
  {S : K → InternalPrice.Site α} {P : Finset α}

theorem prefix_unchanged (h : Tiles old new path U S P ls) (u : List ι)
    (hu : cover U u = P) (a : W → Bool) (k : W) :
    P ∪ before (fun w => cover U (if a w then new w else old w)) ls k =
      P ∪ before (fun w => cover U (old w)) ls k := by
  induction h generalizing u with
  | done => rfl
  | @add P x xs hx _ ih =>
    have he : P ∪ cover U (if a x then new x else old x) = P ∪ cover U (old x) := by
      split
      · have hp := (hx u [] hu).cover_eq
        simpa only [List.append_nil, cover_append, hu] using hp.symm
      · rfl
    simp only [before]
    split
    · rfl
    · rw [← union_assoc, ← union_assoc, he]
      exact ih (u ++ old x) (by rw [cover_append, hu])

end
end SFM.LiveProgress

namespace SFM.LiveProgress.Frame
open Finset Slab InternalPrice SampleGrid PressureAssembly Interleave
noncomputable section

variable {α ι σ β Ω K : Type*} {W : Type} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β]
  {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι} {A : Frame D r t Ω}
  [Fintype W] [DecidableEq W] [Fintype K] {s : Budget.Scale}

/-- The deterministic insertion request for one finite collection of
windows. The types of windows may vary from one request to the next. -/
structure Card (A : Frame D r t Ω) where
  {W : Type}
  [finite : Fintype W]
  [dec : DecidableEq W]
  B : A.Windows W
  v : W → List ι
  left : W → List (List ι)
  right : W → List (List ι)

attribute [instance] Card.finite Card.dec

namespace Card
variable (c : A.Card)

structure Entry where
  setting : A.Setting (c.W → Bool)
  order : List c.W
  nodup : order.Nodup
  full : order.toFinset = univ
  active : ∀ k ∈ order, ∑ a ∈ setting.μ.support,
    (if a k then setting.μ.prob a else 0) = c.B.prob k
  pieces : ↥A.ν.support → (c.W → Bool) → c.W → List ι
  whole : ∀ o : ↥A.ν.support, ∀ a ∈ setting.μ.support,
    (order.map (pieces o a)).flatten = setting.π o a
  blocks : ∀ o : ↥A.ν.support, ∀ a ∈ setting.μ.support, ∀ k ∈ order, a k = true →
    ∃ x y : List ι, pieces o a k = x ++ inserted (c.v k) (c.left k) (c.right k) ++ y ∧
      before (fun z => cover D.A (pieces o a z)) order k ∪ cover D.A x = c.B.pre k

def route (B : A.Windows W) (v : W → List ι) (l u : W → List (List ι))
    (P : RoutePlan A s K W) (hp : P.p = B.prob) (hb : P.MeasuredBound)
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
    have hpre := prefix_unchanged (P.tiles o) [] rfl a k
    rw [empty_union, empty_union] at hpre
    exact ⟨x,y, (ite_eq_left ha).trans hx, (congrArg (· ∪ cover D.A x) hpre).trans hy⟩

variable {I : Type*} {f : I → A.Card} (M : ∀ i, (f i).Entry)

def settings (i : I) : A.Setting ((f i).W → Bool) := (M i).setting

def place (i : I) : (f i).B.Placement (settings M) (f i).v (f i).left (f i).right where
  i := i
  order := (M i).order
  nodup := (M i).nodup
  full := (M i).full
  patterns := (M i).setting.μ
  active := (M i).active
  encode := id
  valid _ h := h
  same _ := rfl
  pieces := (M i).pieces
  whole := (M i).whole
  blocks := (M i).blocks

theorem in_catalog (h : c ∈ Set.range f) :
    Nonempty (c.B.Placement (settings M) c.v c.left c.right) := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨place M i⟩

end Card
end
end SFM.LiveProgress.Frame
