module
public import SFM.SparsePublic
public import SFM.BaseFieldParities

/-!
# The actual two-threshold masks in the local minor

Our windows start one period below zero. Their integer cell indices
therefore differ from the row numbering by one. The local labels are
those of the full enlargement, including unsupported labels. Both
masks lift with exactly the same preceding prefix.
-/

@[expose] public section
namespace SFM.Sparse.Parity
open Finset Widths Folds BaseField SignBase
noncomputable section

variable {ι Y : Type*} {m : ℕ} {R : ℝ} {q φ : ι → ℝ} {p : Fin 2} {u : Rows m}

def number (p : Fin 2) (u : Rows m) : ℤ := (index p u : ℤ) - 1

theorem isParity (m : ℕ) (p : Fin 2) :
    Windows.Parity (fun u : Rows m => number p u) := by
  constructor
  · intro i j he
    simp only [number,index] at he
    exact Fin.ext (by omega)
  · intro i j
    simp only [number,index]
    omega

theorem start (R : ℝ) (p : Fin 2) (u : Rows m) : Windows.lo R (number p u) = lo R p u := by
  rw [Windows.lo,number,Int.cast_sub,Int.cast_one,Int.cast_natCast,lo,hi]
  ring

theorem stop_eq (R : ℝ) (p : Fin 2) (u : Rows m) : Windows.hi R (number p u) = hi R p u := by
  rw [Windows.hi,number,Int.cast_sub,Int.cast_one,Int.cast_natCast,sub_add_cancel]
  rfl

abbrev Region (R : ℝ) (p : Fin 2) (u : Rows m) (q : ι → ℝ) :=
  Windows.Region R (number p u) q

abbrev labels (R : ℝ) (p : Fin 2) (u : Rows m) (q : ι → ℝ) :=
  Windows.labels R (number p u) q

theorem bounds (x : Region R p u q) :
    lo R p u - R/4 ≤ q x.val ∧ q x.val < hi R p u + R/4 := by
  rw [← start,← stop_eq]
  exact x.property

theorem row_span (hR : 0 < R) (x y : Region R p u q) : q x.val - q y.val ≤ 2 * R := by
  linarith only [(bounds x).2, (bounds y).1, width R p u, hR]

theorem window_map {a b c δ : ℝ} {S : List (ℝ × ℝ)} {G : Finset ℝ}
    (h : Window G q φ c δ a b S) (e : Y ↪ ι) :
    Window G (q ∘ e) (φ ∘ e) c δ a b S := by
  induction h with
  | run hr hs => exact .run ⟨hr.span,fun i => hr.bound (e i),fun i => hr.fixed (e i)⟩ hs
  | join _ _ ha hb => exact .join ha hb

variable [Fintype ι] [DecidableEq ι] {f : Finset ι → ℝ}

abbrev before (R : ℝ) (p : Fin 2) (u : Rows m) (q : ι → ℝ) :=
  Windows.preceding R (number p u) q

abbrev restricted (R : ℝ) (p : Fin 2) (u : Rows m) (q : ι → ℝ) (f : Finset ι → ℝ) :=
  minor (labels R p u q) f (before R p u q)

theorem widths [Fintype Y] (hR : 0 < R) (p : Fin 2) (m : ℕ)
    (hf : IsSubmodular f) (he : f ∅ = 0) (q : ι → ℝ) (v : Y → ι → ℝ) :
    (∑ u : Rows m, ∑ j, centeredWidth (restricted R p u q f)
      (q ∘ labels R p u q) (v j ∘ labels R p u q)) ≤ ∑ j, centeredWidth f q (v j) :=
  (isParity m p).widths hR hf he q v

theorem masks_local (hφ : ∀ i, |φ i| ≤ R/4)
    {a t : ℝ} (ha : lo R p u ≤ a) (ht : a < t) (hb : t ≤ hi R p u) :
    let e := labels R p u q
    let F := before R p u q
    F ∪ (upperSet ((q ∘ e) + (φ ∘ e)) t).map e = upperSet (q + φ) t ∧
    F ∪ (above ((q ∘ e) - (φ ∘ e)) a).map e = above (q - φ) a := by
  have ht' : Windows.lo R (number p u) ≤ a := (start R p u).trans_le ha
  have hb' : t ≤ Windows.hi R (number p u) := hb.trans_eq (stop_eq R p u).symm
  constructor
  · ext i
    simp only [before, Windows.preceding, mem_union, mem_map, mem_upperSet,
      Pi.add_apply,Function.comp_apply]
    constructor
    · rintro (h | ⟨j,h,rfl⟩)
      · linarith only [h,hb',(abs_le.mp (hφ i)).1]
      · exact h
    · intro h
      rcases le_or_gt (Windows.hi R (number p u)+R/4) (q i) with h' | h'
      · exact .inl h'
      · exact .inr ⟨⟨i,by linarith only [h,ht,ht',(abs_le.mp (hφ i)).2],h'⟩,h,rfl⟩
  · ext i
    simp only [before, Windows.preceding, mem_union, mem_map, mem_upperSet,
      mem_above,Pi.sub_apply,Function.comp_apply]
    constructor
    · rintro (h | ⟨j,h,rfl⟩)
      · linarith only [h,hb',ht,(abs_le.mp (hφ i)).2]
      · exact h
    · intro h
      rcases le_or_gt (Windows.hi R (number p u)+R/4) (q i) with h' | h'
      · exact .inl h'
      · exact .inr ⟨⟨i,by linarith only [h,ht',(abs_le.mp (hφ i)).1],h'⟩,h,rfl⟩

theorem mass_local (hφ : ∀ i, |φ i| ≤ R/4)
    {a t : ℝ} (ha : lo R p u ≤ a) (ht : a < t) (hb : t ≤ hi R p u)
    (f : Finset ι → ℝ) :
    Folds.measured (restricted R p u q f) (q ∘ labels R p u q) (φ ∘ labels R p u q) a t =
      Folds.measured f q φ a t := by
  obtain ⟨hp,hm⟩ := masks_local (q := q) hφ ha ht hb
  rw [Folds.measured,restricted,gap_minor,hp,hm]
  rfl

end
end SFM.Sparse.Parity
