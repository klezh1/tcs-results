module

public import SFM.BaseFieldDeckSides

/-!
# Every pressure insertion is a calibrated interleaving

Either side can move. The same comparison list supports every cut in
its order of tiles, including empty cuts and the two extreme cuts.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Interleave PriceTransport PressureAssembly
open scoped Classical
noncomputable section

variable {α ι W : Type}

theorem split_inserted {u v : List ι} {x y : List (List ι)}
    (h : u.Disjoint v) (he : x.flatten ++ y.flatten = u) :
    ∃ p : ι → Bool, (inserted v x y).filter p = u ∧
      (inserted v x y).filter (fun i => !p i) = v := by
  let p := fun i => decide (i ∈ u)
  have hx (i : ι) (hi : i ∈ x.flatten) : p i = true :=
    decide_eq_true (he ▸ List.mem_append_left y.flatten hi)
  have hy (i : ι) (hi : i ∈ y.flatten) : p i = true :=
    decide_eq_true (he ▸ List.mem_append_right x.flatten hi)
  have hv (i : ι) (hi : i ∈ v) : p i = false :=
    decide_eq_false fun hu => h hu hi
  refine ⟨p,?_,?_⟩
  · rw [inserted,List.filter_append,List.filter_append,List.filter_eq_self.mpr hx,
      List.filter_eq_self.mpr hy,List.filter_eq_nil_iff.mpr (by intro i hi; simp [hv i hi]),
      List.append_nil,he]
  · rw [inserted,List.filter_append,List.filter_append,
      List.filter_eq_nil_iff.mpr (by intro i hi; simp [hx i hi]),
      List.filter_eq_self.mpr (by intro i hi; simp [hv i hi]),
      List.filter_eq_nil_iff.mpr (by intro i hi; simp [hy i hi]),
      List.nil_append,List.append_nil]

namespace Deck
variable {rep : ι → α} [Fintype W]
    {B Z : W → Type} [∀ w, Fintype (B w)] [∀ w, DecidableEq (B w)]
    [∀ w, Fintype (Z w)] [DecidableEq α] {R : ∀ w, Scene α ι (B w) (Z w)}
    {l : W → List ι} {T : ∀ w, (R w).Design (l w)} (D : Deck T rep)
    (π : D.left.side.Draw) (σ : D.right.side.Draw) (w : W)

theorem allowed {v : List ι} (p : ι → Bool)
    (hl : v.filter p = D.left.side.atoms π w)
    (hr : v.filter (fun i => !p i) = D.right.side.atoms σ w) : (T w).Allowed v := by
  rw [D.left.atoms] at hl
  rw [D.right.atoms] at hr
  exact ⟨_,_,p,D.left.within_key π w (D.first w),D.right.within_key σ w (D.second w),hl,hr⟩

theorem insert_left {x y : List (List ι)} (he : x ++ y = D.left.side.order π w) :
    (T w).Allowed (inserted (D.right.side.atoms σ w) x y) := by
  have hh : x.flatten ++ y.flatten = D.left.side.atoms π w := by
    rw [← List.flatten_append,he]
    rfl
  obtain ⟨p,hl,hr⟩ := split_inserted (D.disjoint π σ w) hh
  exact D.allowed π σ w p hl hr

theorem insert_right {x y : List (List ι)} (he : x ++ y = D.right.side.order σ w) :
    (T w).Allowed (inserted (D.left.side.atoms π w) x y) := by
  have hh : x.flatten ++ y.flatten = D.right.side.atoms σ w := by
    rw [← List.flatten_append,he]
    rfl
  obtain ⟨p,hr,hl⟩ := split_inserted (D.disjoint π σ w).symm hh
  exact D.allowed π σ w (fun i => !p i) hl (by simpa using hr)

end Deck
end
end SFM.BaseField
