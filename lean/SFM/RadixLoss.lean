module
public import SFM.RadixPath
public import SFM.CompetitorLayers
public import SFM.CompetitorTransport

/-!
# Complete ordered-loss estimate from separating fields

Start with any decreasing score order, and sort to the requested
permutation by the concrete radix path. Every promoted pair is in the
requested order afterwards. The premise on inversions therefore supplies
the one-layer score comparison. No existence assumption on layers or on
a complete order estimate is needed.
-/

@[expose] public section
namespace SFM.Radix
open Finset SignBase Greedy Lovasz Widths Layers Transport Competitor Slab
noncomputable section

variable {α ι : Type*} [Fintype α] [DecidableEq α]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {f : Finset α → ℝ} {D : α → α → ℝ} {C β η : ℝ}

def allowance (α ι : Type*) [Fintype α] [Fintype ι] :=
  2 * (((bits α ^ 2 : ℕ) : ℝ) + 1) * (4 * (Fintype.card ι : ℝ) + 2)

omit [DecidableEq α] [DecidableEq ι] [Nonempty ι] in
theorem slope_le (hη : 0 ≤ η) (h : allowance α ι * η ≤ β) : η ≤ β := by
  have hx : 1 ≤ allowance α ι := by
    unfold allowance
    have h0 : 0 ≤ ((bits α ^ 2 : ℕ) : ℝ) := by positivity
    have h1 : 0 ≤ (Fintype.card ι : ℝ) := by positivity
    nlinarith only [h0, h1, mul_nonneg h0 h1]
  exact (le_mul_of_one_le_left hη hx).trans h

theorem ordered_loss (hf : IsSubmodular f) (he : f ∅ = 0)
    (q : α → ℝ) (hD : IsPseudometric D) (v : ι → α → ℝ) (hC : 1 ≤ C)
    (hdom : ∀ i j, D i j ≤ C * univ.sup' univ_nonempty (fun a => |v a i - v a j|))
    (hβ : 0 < β) (hrad : β ≤ (128 * C * (Fintype.card ι : ℝ) ^ 3)⁻¹)
    (hη : 0 ≤ η) (hsmall : allowance α ι * η ≤ β) :
    OrderedLoss f D q η (∑ a, centeredWidth f q (v a)) := by
  intro p hp
  obtain ⟨s, hs⟩ := exists_sorted q
  let m := bits α ^ 2
  let x := fun t => loss f q (greedyOn (serial s p t) f univ)
  let J := ∑ a, centeredWidth f q (v a)
  have h0 : x 0 = 0 := by
    unfold x loss
    rw [same_greedy f _ s.toEmbedding (initial_order s p), greedyOn_attains s.toEmbedding he q hs,
      sub_self]
  have hn (k : ℕ) (_ : k ≤ m) : 0 ≤ x k :=
    sub_nonneg.mpr (dot_le_lovasz (isBase_greedyOn (serial s p k) hf he) q)
  have hw (k : ℕ) (_ : k < m) : Step β η (Fintype.card ι : ℝ) J (x k) (x (k+1)) := by
    obtain ⟨i, j, h, h'⟩ := serial_step s p k
    unfold x
    rw [h, same_greedy f (serial s p (k+1)) (state s p i j) h']
    refine layer_step hf he _ _ (chain s p i j) (before s p i j) (after s p i j)
      (A s p i j) (B s p i j) (swap s p i j) (fixed s p i j) q hD hη ?_
      v hC hdom hβ.le hrad
    intro a b h1 h2
    apply le_of_not_gt
    intro ht
    rw [hD.symm a b] at ht
    exact (reversed s p i j a b h1 h2).not_gt (hp b a ht)
  have hJ : 0 ≤ J := sum_nonneg fun _ _ => width_nonneg hf he _ _
  have hx := step_prefix hβ hη (Nat.cast_nonneg _) hJ (le_refl m) hsmall x hn hw m (le_refl m)
  rw [h0, mul_zero, zero_add] at hx
  unfold x m at hx
  rwa [same_greedy f _ p.toEmbedding (final_order s p)] at hx

/-- In particular, the representative order of a slab visit has both
properties used for shifted thresholds. -/
theorem support {γ σ δ : Type*} [Fintype γ] [DecidableEq γ] [LinearOrder δ]
    {r : γ ↪ δ} {A : Layout γ α σ} (V : Visit A r)
    (hD : IsPseudometric D) (v : ι → α → ℝ) (hC : 1 ≤ C)
    (hdom : ∀ i j, D i j ≤ C * univ.sup' univ_nonempty (fun a => |v a i - v a j|))
    (hβ : 0 < β) (hrad : β ≤ (128 * C * (Fintype.card ι : ℝ) ^ 3)⁻¹)
    (hη : 0 ≤ η) (hsmall : allowance α ι * η ≤ β) :
    let J := ∑ a, centeredWidth (table A.A V.f) A.q (v a)
    Support (table A.A V.f) D A.q V.g η J J := by
  have hp := partition_of_perm A (.refl _)
  refine support_of_fields V v hD.nonneg hC hdom hη ((slope_le hη hsmall).trans hrad) ?_
  exact ordered_loss (table_submodular A.A V.submodular hp.separate)
    (by simp [table, V.normalized]) _ hD v hC hdom hβ hrad hη hsmall

end
end SFM.Radix
