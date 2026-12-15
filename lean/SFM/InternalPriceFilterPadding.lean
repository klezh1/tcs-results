module

public import SFM.InternalPriceBands

/-!
# Extending all same-parity filter windows to one reference order

The enlarged ranges are separated on the common scalar axis. The
conclusion covers windows that miss the reference order completely,
as required by the full sparse index set.
-/

@[expose] public section
namespace SFM.FilterPilot
open Finset BaseField BaseField.Windows Interleave
noncomputable section

variable {α ι σ W : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    {h : ℝ} (D : Slab.Layout α ι σ)

theorem above_anti {x y : ℝ} (hxy : x ≤ y) :
    (above D.q D.order y).length ≤ (above D.q D.order x).length := by
  have he : above D.q (above D.q D.order x) y = above D.q D.order y := by
    unfold above
    rw [List.filter_filter]
    refine List.filter_congr fun i _ => ?_
    by_cases hi : y ≤ D.q i
    · simp [hi,hxy.trans hi]
    · simp [hi]
  rw [← he]
  exact List.length_filter_le _ _

theorem separated {i j : ℤ} (hh : 0 < h) (hlt : j < i) (he : i % 2 = j % 2) :
    (above D.q D.order (hi h i + h/4)).length + (block D h i).length ≤
      (above D.q D.order (hi h j + h/4)).length := by
  rw [← List.length_append,← part D i hh]
  exact above_anti D (dispersed hh hlt he)

variable [Fintype W] [DecidableEq W] [Nonempty W] {index : W → ℤ}

theorem padding (hp : Parity index) (hh : 0 < h) :
    Nonempty (BaseField.Padding D.A (fun w => block D h (index w))
      (fun w => prior D h (index w)) D.order) := by
  refine Padding.exists_of_segments _ (fun w => above D.q D.order (hi h (index w) + h/4))
    (fun w => below D.q D.order (lo h (index w) - h/4)) D.order D.A _
    (fun w => segment D _ hh) (fun w => prior_eq D _ h) ?_
  intro i j hne
  rcases lt_or_gt_of_ne (hp.inj.ne hne) with ht | ht
  · exact .inr (separated D hh ht (hp.fixed j i))
  · exact .inl (separated D hh ht (hp.fixed i j))

end
end SFM.FilterPilot
