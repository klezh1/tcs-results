module

public import SFM.BaseFieldSupport

/-!
# The sorted order minimizes the weighted residual

The priority used to price a comparison is monotone in the
lexicographic key. Thus sorting by that key attains the support
of the priority independently of the local table.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport PriceTransport.Pass Slots Widths
noncomputable section

variable {α ι B Z : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {R : Scene α ι B Z} {P : Finset α} {l m : List ι} {f : Finset α → ℝ}

theorem key_mono [Nonempty Z] {i j : ι} (h : R.key i ≤ R.key j) :
    R.Y (R.label i) ≤ R.Y (R.label j) := by
  rcases h.eq_or_lt with h|h
  · have he : sameKey R.N R.b R.u R.q R.z R.F R.G (R.label i) (R.label j) :=
      key_eq.mp h
    exact (he.priority_eq R.h).le
  have hi : invertedPair R.N R.b R.u R.q R.z R.F R.G (R.label i) (R.label j) :=
    key_lt.mp h
  have hh := R.tracks.merge_gain R.pitch R.span hi
  have hs : 0 ≤ step R.F R.G R.h R.u (R.label i) (R.label j) := by
    rw [step]
    split
    · exact R.tracks.positive.le
    · exact R.tracks.positive.le.trans R.pitch
  exact sub_nonneg.mp (hs.trans hh.1)

theorem Segment.support_le (h : R.Segment P l) (hf : IsSubmodular f) (hp : l.Perm m)
    {v : B → ℝ} (ho : m.Pairwise fun i j => v (R.label j) ≤ v (R.label i)) :
    priceScan R.atom R.label f P v l ≤ priceScan R.atom R.label f P v m := by
  rw [← scan_dot,← scan_dot,← scan_support R.atom R.label f P ho,
    ← scan_perm R.atom R.label f P hp]
  exact dot_le_lovasz (scan_base R.atom R.label hf P h.pairs) v

theorem Segment.optimal [Nonempty Z] (h : R.Segment P l) (hf : IsSubmodular f) :
    R.residual f P (R.sorted l) ≤ R.residual f P l := by
  have hs : (R.sorted l).Pairwise (fun i j => R.Y (R.label j) ≤ R.Y (R.label i)) :=
    (R.sorted_order l).imp (fun h => key_mono h)
  have hp := R.sorted_perm l
  unfold Scene.residual
  rw [← sub_nonneg,scanWeighted_change _ _ _ _ (fun _ => hp.mem_iff)]
  exact sub_nonneg.mpr (h.support_le hf hp hs)

theorem Ordered.equal (ho : R.Ordered l) (hm : R.Ordered m) (hp : l.Perm m) :
    R.score f P m = R.score f P l := by
  unfold score
  rw [← scan_dot,← scan_dot,← scan_support R.atom R.label f P ho,
    ← scan_support R.atom R.label f P hm,scan_perm R.atom R.label f P hp]

end
end SFM.BaseField.Scene
