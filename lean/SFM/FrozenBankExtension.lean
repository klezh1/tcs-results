module

public import SFM.BaseFieldStratum
import Mathlib.Tactic.Positivity

/-!
# Extending a birth coordinate across one reset

The unmarked set is nonempty and the two pseudometrics compare there.
A half-Lipschitz birth coordinate therefore admits a clipped McShane
extension. Its deviation from a nearest unmarked value is at most the
distance to that set. Only marked points can enter new transition bands.
-/

@[expose] public section
namespace SFM.BaseField.Frozen
open Finset
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {ν μ : α → α → ℝ} {Z : Finset α}
    {a : ℝ}

/-- ν is the birth distance and μ the distance at the current reset. -/
structure Transfer (ν μ : α → α → ℝ) (Z : Finset α) : Prop where
  geo : Anchor.Geometry univ μ
  outside : Zᶜ.Nonempty
  compare : ∀ i ∉ Z, ∀ j ∉ Z, ν i j ≤ 2 * μ i j ∧ μ i j ≤ 2 * ν i j

namespace Transfer
variable (H : Transfer ν μ Z)

def dist (i : α) := Zᶜ.inf' H.outside (μ i)

def extend (a : ℝ) (v : α → ℝ) (i : α) :=
  min (2*a) (Zᶜ.inf' H.outside (fun j ↦ v j + μ i j))

theorem nearest (i : α) : ∃ j ∉ Z, H.dist i = μ i j := by
  obtain ⟨j,hj,he⟩ := exists_mem_eq_inf' H.outside (μ i)
  exact ⟨j,mem_compl.mp hj,he⟩

theorem dist_nn (i : α) : 0 ≤ H.dist i :=
  le_inf' _ _ fun j _ ↦ Sparse.nn H.geo i j

theorem dist_eq {i : α} (hi : i ∉ Z) : H.dist i = 0 :=
  le_antisymm ((inf'_le (μ i) (mem_compl.mpr hi)).trans_eq (H.geo.self _ (mem_univ _)))
    (H.dist_nn _)

private theorem cone (v : α → ℝ) (i k : α) :
    Zᶜ.inf' H.outside (fun j ↦ v j + μ i j) ≤
      μ i k + Zᶜ.inf' H.outside (fun j ↦ v j + μ k j) := by
  obtain ⟨j,hj,he⟩ := exists_mem_eq_inf' H.outside (fun j ↦ v j + μ k j)
  rw [he]
  apply (inf'_le _ hj).trans
  linarith only [H.geo.triangle i (mem_univ _) k (mem_univ _) j (mem_univ _)]

theorem dist_lip (i j : α) : |H.dist i - H.dist j| ≤ μ i j := by
  have h := H.cone (fun _ ↦ 0) i j
  have h' := H.cone (fun _ ↦ 0) j i
  rw [H.geo.symm j (mem_univ _) i (mem_univ _)] at h'
  simp only [zero_add] at h h'
  unfold dist
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem range (ha : 0 ≤ a) {v : α → ℝ} (hv : ∀ i, 0 ≤ v i) (i : α) :
    0 ≤ H.extend a v i ∧ H.extend a v i ≤ 2*a :=
  ⟨le_min (by positivity) (le_inf' _ _ fun j _ ↦ add_nonneg (hv _) (Sparse.nn H.geo i j)),
    min_le_left _ _⟩

theorem lip (a : ℝ) (v : α → ℝ) (i j : α) :
    |H.extend a v i - H.extend a v j| ≤ μ i j := by
  have h' := H.cone v j i
  rw [H.geo.symm j (mem_univ _) i (mem_univ _)] at h'
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_self,abs_zero]
  exact max_le (Sparse.nn H.geo i j)
    (abs_sub_le_iff.mpr ⟨by linarith only [H.cone v i j],by linarith only [h']⟩)

theorem fixed {v : α → ℝ} (hv : ∀ i, v i ≤ 2*a)
    (hl : ∀ i j, 2 * |v i - v j| ≤ ν i j) {i : α} (hi : i ∉ Z) :
    H.extend a v i = v i := by
  apply le_antisymm
  · apply (min_le_right _ _).trans
    apply (inf'_le _ (mem_compl.mpr hi)).trans
    simp only [H.geo.self _ (mem_univ _), add_zero, le_refl]
  · refine le_min (hv _) (le_inf' _ _ ?_)
    intro j hj
    have hc := (hl i j).trans (H.compare i hi j (mem_compl.mp hj)).1
    linarith only [hc,le_abs_self (v i - v j)]

theorem close {v : α → ℝ} (hv : ∀ i, v i ≤ 2*a)
    (hl : ∀ i j, 2 * |v i - v j| ≤ ν i j) {i j : α} (hj : j ∉ Z)
    (he : H.dist i = μ i j) : |H.extend a v i - v j| ≤ H.dist i := by
  have h := H.lip a v i j
  rwa [H.fixed hv hl hj,← he] at h

theorem grow {x v : α → ℝ} (he : ∀ i ∉ Z, x i = v i) (t w : ℝ) :
    (transition x t w).card ≤ (transition v t w).card + Z.card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  by_cases h : i ∈ Z
  · exact mem_union_right _ h
  · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    rw [← he i h]
    exact (mem_filter.mp hi).2

theorem near {i j p q : α} (hp : p ∉ Z) (hq : q ∉ Z)
    (hi : H.dist i = μ i p) (hj : H.dist j = μ j q)
    (hij : a ≤ μ i j) (hd : H.dist i + H.dist j ≤ a / 16) :
    15 * a / 32 ≤ ν p q := by
  linarith only [hi,hj,hij,hd,(H.compare p hp q hq).2,
    H.geo.triangle i (mem_univ _) p (mem_univ _) j (mem_univ _),
    H.geo.triangle p (mem_univ _) q (mem_univ _) j (mem_univ _),
    H.geo.symm j (mem_univ _) q (mem_univ _)]

end Transfer
end
end SFM.BaseField.Frozen
