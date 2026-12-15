module

public import SFM.Intervals
public import SFM.FoldsStrip

/-!
# Charging exact-center ties to the original field widths

Ordering the distinct tie values from largest to smallest gives
disjoint intervals of a decreasing center order. The greedy vector
of that order has zero center loss and is tight at both endpoints
of every tie. Ties of size zero, and missing values, cause no change.
-/

@[expose] public section
namespace SFM.LiveProgress.Ties
open Finset Widths Folds Intervals Greedy Lovasz SignBase Transport
noncomputable section

variable {ι W Z : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℝ} {c : W → ℝ}

abbrev Block (q : ι → ℝ) (x : ℝ) := {i // q i = x}

def labels (q : ι → ℝ) (x : ℝ) : Block q x ↪ ι := Function.Embedding.subtype _

omit [DecidableEq ι] in
theorem labels_iff (q : ι → ℝ) (x : ℝ) (i : ι) :
    i ∈ univ.map (labels q x) ↔ q i = x := by
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact j.property
  · intro hi
    exact mem_map.mpr ⟨⟨i,hi⟩,mem_univ _,rfl⟩

theorem whole (q : ι → ℝ) (x : ℝ) :
    above q x ∪ univ.map (labels q x) = upperSet q x := by
  ext i
  rw [mem_union, labels_iff, mem_above, mem_upperSet, eq_comm]
  exact le_iff_lt_or_eq.symm

theorem chain [LinearOrder W] (hc : ∀ i j, i < j → c j < c i) (q : ι → ℝ) :
    Chain (fun k => above q (c k)) (fun k => labels q (c k)) := by
  constructor
  · intro k
    exact disjoint_left.mpr fun i hi hi' =>
      ((mem_above _ _ _).mp hi).ne ((labels_iff _ _ _).mp hi').symm
  · intro k l h
    rw [whole]
    exact fun _ hi => (mem_above _ _ _).mpr ((hc k l h).trans_le ((mem_upperSet _ _ _).mp hi))

theorem widths [Fintype W] [Fintype Z] (hc : Function.Injective c)
    {f : Finset ι → ℝ} (hf : IsSubmodular f) (he : f ∅ = 0)
    (q : ι → ℝ) (v : Z → ι → ℝ) :
    (∑ k, ∑ z, centeredWidth (minor (labels q (c k)) f (above q (c k)))
      (q ∘ labels q (c k)) (v z ∘ labels q (c k))) ≤
      ∑ z, centeredWidth f q (v z) := by
  let := LinearOrder.lift' (fun k => -(c k)) (fun _ _ h => hc (neg_injective h))
  have hi := chain (c := c) (fun _ _ h => neg_lt_neg_iff.mp h) q
  obtain ⟨p, hs⟩ := exists_sorted q
  have hr : Consecutive p.toEmbedding (fun k => above q (c k))
      (fun k => labels q (c k)) := by
    intro k
    rw [whole]
    exact ⟨fun i hi j h => (mem_above _ _ _).mpr (((mem_above _ _ _).mp hi).trans_le (hs j i h)),
      fun i hi j h => (mem_upperSet _ _ _).mpr (((mem_upperSet _ _ _).mp hi).trans (hs j i h))⟩
  have ht := greedy_tight he _ hr
  have hb := isBase_greedyOn p.toEmbedding hf he
  have hl : loss f q (greedyOn p.toEmbedding f univ) = 0 :=
    sub_eq_zero.mpr (greedyOn_attains p.toEmbedding he q hs)
  simpa only [hl, mul_zero, add_zero] using local_widths hf he hb hi ht univ q v

end
end SFM.LiveProgress.Ties
