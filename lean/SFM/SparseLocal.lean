module
public import SFM.SparseContact
public import SFM.FoldsWindow
import Mathlib.Tactic.Positivity

/-!
# Sparse strip partitions using only the local support

An atom whose two scores are on the same side of the window cannot
introduce a breakpoint. We replace its angle by the exterior constant
for the subdivision only. All subsequent measurements use the original
angles. With no supported atom in the enlargement the bill is zero
for every input table.
-/

@[expose] public section
namespace SFM.Sparse
open Finset Widths Folds
noncomputable section

variable {ι : Type*} {q φ ψ : ι → ℝ} {R : Finset ℝ} {S : List (ℝ × ℝ)}
  {a b u v c δ ζ : ℝ} {n k : ℕ}

/-- The only supported labels that can change a score in this window. -/
def hit (D : Finset ι) (q : ι → ℝ) (c a b : ℝ) :=
  D.filter fun i => a-c ≤ q i ∧ q i < b+c

theorem move_breaks (h : Window R q ψ c δ a b S)
    (hb : ∀ i, |φ i| ≤ c)
    (hs : ∀ i, ψ i = φ i ∨ q i+c ≤ a ∨ b ≤ q i-c) :
    Window R q φ c δ a b S := by
  induction h with
  | @run a b S hr hS =>
    refine .run ⟨hr.span, hb, ?_⟩ hS
    intro i
    rcases hs i with he | h₁ | h₂
    · rw [← he]; exact hr.fixed i
    · right
      exact ⟨Or.inl (by linarith only [h₁, (abs_le.mp (hb i)).2]),
        Or.inl (by linarith only [h₁, (abs_le.mp (hb i)).1])⟩
    · right
      exact ⟨Or.inr (by linarith only [h₂, (abs_le.mp (hb i)).1]),
        Or.inr (by linarith only [h₂, (abs_le.mp (hb i)).2])⟩
  | join l r ihl ihr =>
    refine .join (ihl ?_) (ihr ?_)
    · intro i
      exact (hs i).imp_right fun h => h.imp_right fun h' => r.le.trans h'
    · intro i
      exact (hs i).imp_right fun h => h.imp_left fun h' => h'.trans l.le

/-- There is one common grid for the true angular scores and the
constant exterior scores, independently of the local support. -/
theorem local_partition (hm : Mesh R a ζ n)
    (hgrid : Folds.Grid R q φ) (hfixed : Folds.Grid R q (fun _ => c))
    (D : Finset ι) (hext : ∀ i ∉ D, φ i = c) (hbound : ∀ i, |φ i| ≤ c)
    (hc : 0 ≤ c) {x : ℝ} (hx : x ∈ R) (hl : x-a ≤ 2*c)
    (hr : tick a ζ n-x ≤ 2*c)
    (hk : 0 < k) (hδ : 0 ≤ δ) (hacc : 1 ≤ δ * (k:ℝ)) :
    ∃ S, Window R q φ c δ a (tick a ζ n) S ∧
      S.length ≤ (2 * (hit D q c a (tick a ζ n)).card + 2) *
        (4 * k * (Nat.clog 2 n + 1) + 1) := by
  classical
  let V := hit D q c a (tick a ζ n)
  let ψ i := if i ∈ V then φ i else c
  have hψ : Folds.Grid R q ψ := by
    refine ⟨hgrid.nonempty, ?_, ?_⟩
    · intro i
      unfold ψ
      split
      · exact hgrid.plus i
      · exact hfixed.plus i
    · intro i
      unfold ψ
      split
      · exact hgrid.minus i
      · exact hfixed.minus i
  have he' : ∀ i ∉ V, ψ i = c := fun _ hi => ite_eq_right hi
  have hb' (i : ι) : |ψ i| ≤ c := by
    unfold ψ
    split
    · exact hbound i
    · exact (abs_of_nonneg hc).le
  obtain ⟨S, hS, hsize⟩ := hm.window hψ V he' hb' hx hl hr hk hδ hacc
  refine ⟨S, move_breaks hS hbound ?_, hsize⟩
  intro i
  by_cases hi : i ∈ V
  · exact Or.inl (ite_eq_left hi)
  by_cases hd : i ∈ D
  · right
    by_cases h₁ : a-c ≤ q i
    · exact Or.inr (le_sub_iff_add_le.mpr (le_of_not_gt fun h' =>
        hi (mem_filter.mpr ⟨hd,h₁,h'⟩)))
    · exact Or.inl (by linarith only [h₁])
  · exact Or.inl ((he' i hi).trans (hext i hd).symm)

private theorem strip_interval {z : ℝ × ℝ} (h : Strips R a b δ u v S) (hz : z ∈ S) :
    u ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ v := by
  induction h with
  | nil => simp at hz
  | cons h t ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨le_rfl,h.lt,t.le⟩
    obtain ⟨h₁,h₂,h₃⟩ := ih hz
    exact ⟨h.lt.le.trans h₁,h₂,h₃⟩

theorem window_strip {z : ℝ × ℝ} (h : Window R q φ c δ a b S) (hz : z ∈ S) :
    a ≤ z.1 ∧ z.2 ≤ b ∧ Strip q φ z.1 z.2 := by
  induction h with
  | run hr hs =>
    obtain ⟨h₁,h₂,h₃⟩ := strip_interval hs hz
    exact ⟨h₁,h₃,⟨_,_,_,hr,h₁,h₂,h₃⟩⟩
  | join h₁ h₂ ih₁ ih₂ =>
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨ha,hb,hs⟩ := ih₁ hz
      exact ⟨ha,hb.trans h₂.le,hs⟩
    · obtain ⟨ha,hb,hs⟩ := ih₂ hz
      exact ⟨h₁.le.trans ha,hb,hs⟩

variable [Fintype ι] [DecidableEq ι]

theorem left_hit {D : Finset ι} {z : ℝ × ℝ} (h : Window R q φ c δ a b S)
    (hz : z ∈ S) (hext : ∀ i ∉ D, φ i = c) (hb : ∀ i, |φ i| ≤ c)
    {i : ι} (hi : i ∈ Strip.left q φ z.1 z.2) : i ∈ hit D q c a b := by
  obtain ⟨ha,hb',hs⟩ := window_strip h hz
  have hn := hs.negative hi
  have h0 := (abs_nonneg _).trans (hb i)
  simp only [Strip.left, mem_sdiff, mem_above, mem_upperSet,
    Pi.sub_apply, Pi.add_apply, not_le] at hi
  refine mem_filter.mpr ⟨?_,?_,?_⟩
  · exact by_contra fun h' => hn.not_ge (h0.trans_eq (hext i h').symm)
  · linarith only [ha, hi.1, (abs_le.mp (hb i)).1]
  · linarith only [hb', hi.2, (abs_le.mp (hb i)).1]

theorem empty_bill {D : Finset ι} (h : Window R q φ c δ a b S)
    (hext : ∀ i ∉ D, φ i = c) (hb : ∀ i, |φ i| ≤ c)
    (h0 : hit D q c a b = ∅) (f : Finset ι → ℝ) :
    tally S (Folds.measured f q φ) = 0 := by
  have hz (z : ℝ × ℝ) (hmem : z ∈ S) : Folds.measured f q φ z.1 z.2 = 0 := by
    have hs : above (q - φ) z.1 ⊆ upperSet (q + φ) z.2 := by
      intro i hi
      by_contra hh
      have he := left_hit h hmem hext hb (i := i) (mem_sdiff.mpr ⟨hi,hh⟩)
      rw [h0] at he
      exact notMem_empty _ he
    rw [Folds.measured, gap, inter_eq_right.mpr hs, union_eq_left.mpr hs]
    ring
  unfold tally
  refine List.sum_eq_zero fun v hv => ?_
  obtain ⟨z, hmem, rfl⟩ := List.mem_map.mp hv
  rw [hz z hmem, mul_zero]

end
end SFM.Sparse
