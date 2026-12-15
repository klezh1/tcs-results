module

public import SFM.BaseFieldBands

/-!
# Recovering the physical rectangle and its energy

The prefix of the two middle bands is exactly the intersection
of the two masks in the projected quotient. The four actual corners
therefore measure the same gap as the angular profile.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots Runs
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {R : Scene α ι B Z} {P : Finset α} {l : List ι} {f : Finset α → ℝ}

def gap (R : Scene α ι B Z) (f : Finset α → ℝ) (P : Finset α) (l : List ι) :=
  Folds.gap (R.localTable f P l) R.F R.G

theorem gap_nn (R : Scene α ι B Z) (P : Finset α) (l : List ι) (hf : IsSubmodular f) :
    0 ≤ R.gap f P l :=
  Folds.gap_nonneg (quotient_submodular R.atom P l R.label R.disjoint hf) _ _

theorem cover_band (R : Scene α ι B Z) (l : List ι) (c : ℕ) (S : Finset B)
    (he : ∀ i, category R.F R.G i = c ↔ i ∈ S) :
    cover R.atom (R.band l c) = expand R.atom l R.label S := by
  unfold band group expand
  rw [Path.cover_perm R.atom ((R.sorted_perm l).filter _)]
  refine congrArg (cover R.atom) (List.filter_congr (fun i _ => ?_))
  simp only [Function.comp_apply,he]

theorem cover_both (R : Scene α ι B Z) (l : List ι) :
    cover R.atom (R.band l 3) = expand R.atom l R.label (R.F ∩ R.G) :=
  R.cover_band l 3 _ (by intro i; rw [category,mem_inter]; split_ifs <;> simp_all)

theorem cover_left (R : Scene α ι B Z) (l : List ι) :
    cover R.atom (R.band l 2) = expand R.atom l R.label (R.F \ R.G) :=
  R.cover_band l 2 _ (by intro i; rw [category,mem_sdiff]; split_ifs <;> simp_all)

theorem cover_right (R : Scene α ι B Z) (l : List ι) :
    cover R.atom (R.band l 1) = expand R.atom l R.label (R.G \ R.F) :=
  R.cover_band l 1 _ (by intro i; rw [category,mem_sdiff]; split_ifs <;> simp_all)

namespace Bands

variable (B' : R.Bands l)

theorem rectangle (f : Finset α → ℝ) (P : Finset α) :
    mass f (start R l P) (cover R.atom (rows B'.left)) (cover R.atom (rows B'.right)) =
      R.gap f P l := by
  rw [B'.first,B'.second,start,R.cover_both,R.cover_left,R.cover_right,gap,Folds.gap_mass]
  simp only [localTable,mass,quotient,expand_union,← union_assoc]
  ring

theorem residual [Nonempty Z] (h : R.Segment P l) (hf : IsSubmodular f) :
    R.residual f (start R l P) B'.middle ≤ R.residual f P l := by
  refine le_trans ?_ (h.optimal hf)
  have hs := (h.perm (R.sorted_perm l)).pairs
  rw [B'.split] at hs ⊢
  exact scanWeighted_slice R.atom R.label hf P hs R.tracks.positive.le
    (R.tracks.positive.le.trans R.pitch)

theorem target [Nonempty Z] (h : R.Segment P l) (hf : IsSubmodular f) :
    Panel.amount R (start R l P) B'.left B'.right f ≤
      R.collectionFactor * (R.residual f P l + 30 * mult Z * (R.h * R.gap f P l)) := by
  rw [Panel.amount,B'.rectangle,← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (B'.residual h hf) (by apply le_of_eq; ring)) R.collectionFactor_nn

theorem change {v : List ι} (hp : B'.middle.Perm v)
    (P : Finset α) (f : Finset α → ℝ) :
    R.score f P (R.band l 3 ++ v ++ R.band l 0) - R.score f P (R.sorted l) =
      R.score f (start R l P) v - R.score f (start R l P) B'.middle := by
  rw [B'.split]
  simp only [score,priceScan,scan_append,cover_append,← Path.cover_perm R.atom hp,start]
  ring

end Bands
end
end SFM.BaseField.Scene
