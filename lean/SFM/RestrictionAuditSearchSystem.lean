module

public import SFM.RestrictionAuditSearchStep

/-!
# A rational decision test for real feasibility

Successive eliminations let the variables in a list vary freely. When all
coordinates have been eliminated it suffices to test the constant terms
at zero. All coefficients manipulated by the decision test are rational.
-/

@[expose] public section
namespace SFM.ValueTree.Affine.Search
open Finset Kernels

variable {Q : Type} [Fintype Q] [Encodable Q]

def eliminate (S : Finset (Clause Q)) (i : Q) : Finset (Clause Q) :=
  S.filter (fun a => a.1.coeff i = 0) ∪
    ((S.filter (fun a => 0 < a.1.coeff i)) ×ˢ
     (S.filter (fun b => b.1.coeff i < 0))).image (fun p => pair i p.1 p.2)

def accepts (S : Finset (Clause Q)) (x : Q → ℝ) := ∀ a ∈ S, holds a x

variable [DecidableEq Q]

theorem eliminate_iff (S : Finset (Clause Q)) (i : Q) (x : Q → ℝ) :
    accepts (eliminate S i) x ↔ ∃ y, accepts S (shift x i y) := by
  let L := S.filter fun a => 0 < a.1.coeff i
  let U := S.filter fun a => a.1.coeff i < 0
  have h := between L U (fun a => endpoint i a x) Prod.snd
  constructor
  · intro v
    obtain ⟨y,hl,hu⟩ := h.mp (fun a ha b hb =>
      (pair_iff i a b x).mp (v _ (mem_union_right _ (mem_image.mpr
        ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩))))
    refine ⟨y,fun a ha => ?_⟩
    rcases lt_trichotomy (a.1.coeff i) 0 with hc|hc|hc
    · exact (upper x y hc).mpr (hu a (mem_filter.mpr ⟨ha,hc⟩))
    · exact (fixed x y hc).mpr (v _ (mem_union_left _ (mem_filter.mpr ⟨ha,hc⟩)))
    · exact (lower x y hc).mpr (hl a (mem_filter.mpr ⟨ha,hc⟩))
  · rintro ⟨y,v⟩ a ha
    rcases mem_union.mp ha with hz|hp
    · obtain ⟨ha,hc⟩ := mem_filter.mp hz
      exact (fixed x y hc).mp (v a ha)
    obtain ⟨⟨l,u⟩,hlu,rfl⟩ := mem_image.mp hp
    obtain ⟨hl,hu⟩ := mem_product.mp hlu
    obtain ⟨hl,hl'⟩ := mem_filter.mp hl
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    exact (pair_iff i l u x).mpr
      (join ((lower x y hl').mp (v l hl)) ((upper x y hu').mp (v u hu)))

theorem project_iff (S : Finset (Clause Q)) (l : List Q) (x : Q → ℝ) :
    accepts (l.foldl eliminate S) x ↔
      ∃ z, (∀ i, i ∉ l → z i = x i) ∧ accepts S z := by
  induction l generalizing S with
  | nil =>
    constructor
    · exact fun h => ⟨x,fun _ _ => rfl,h⟩
    · rintro ⟨z,h,v⟩
      rwa [← funext (fun i => h i (by simp))]
  | cons i l ih =>
    rw [List.foldl_cons,ih]
    constructor
    · rintro ⟨z,h,v⟩
      obtain ⟨y,hy⟩ := (eliminate_iff _ _ _).mp v
      refine ⟨_,?_,hy⟩
      intro j hj
      obtain ⟨hji,hjl⟩ := not_or.mp (mt List.mem_cons.mpr hj)
      simp [shift,hji,h j hjl]
    · rintro ⟨z,h,v⟩
      refine ⟨shift z i (x i - z i),?_,(eliminate_iff _ _ _).mpr ⟨z i - x i,?_⟩⟩
      · intro j hj
        by_cases he : j = i
        · subst j
          simp [shift]
        · simp [shift,he,h j (by simp [he,hj])]
      have he : shift (shift z i (x i - z i)) i (z i - x i) = z := by
        funext j
        unfold shift
        split <;> ring
      rwa [he]

def Test (S : Finset (Clause Q)) : Prop :=
  ∀ a ∈ (Encodable.sortedUniv Q).foldl eliminate S,
    if a.2 then 0 < a.1.constant else 0 ≤ a.1.constant

instance testDecision (S : Finset (Clause Q)) : Decidable (Test S) := by
  unfold Test
  exact inferInstance

theorem test_iff (S : Finset (Clause Q)) :
    Test S ↔ ∃ x, accepts S x := by
  have h := project_iff S (Encodable.sortedUniv Q) 0
  simpa [Test,accepts,holds,bound,Form.eval] using h

end SFM.ValueTree.Affine.Search
