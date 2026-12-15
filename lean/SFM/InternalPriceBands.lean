module

public import SFM.InternalPriceIntervals
public import SFM.FilterPilotWindow

/-!
# Cutting a decreasing order into half-open intervals

The strict upper endpoint of a window belongs to the preceding
prefix. This implements the chosen convention even at a tie and
when there are no atoms in the window.
-/

@[expose] public section
namespace SFM.FilterPilot
open Finset BaseField BaseField.Windows Interleave Widths
noncomputable section

variable {ι : Type} (q : ι → ℝ) (l : List ι)

def above (x : ℝ) := l.filter (fun i => decide (x ≤ q i))
def below (x : ℝ) := l.filter (fun i => decide (q i < x))

theorem cut_order (hs : l.Pairwise (fun i j => q j ≤ q i)) (x : ℝ) :
    l = above q l x ++ below q l x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨ht,hs⟩ := List.pairwise_cons.mp hs
    rcases le_or_gt x (q i) with h | h
    · simpa only [above,below,List.filter_cons,decide_eq_true h,decide_eq_false h.not_gt,
        ite_true,Bool.false_eq_true,ite_false,List.cons_append] using congrArg (List.cons i) (ih hs)
    · have he : above q l x = [] := by
        refine List.filter_eq_nil_iff.mpr ?_
        intro j hj
        simp [((ht j hj).trans_lt h).not_ge]
      have hd := ih hs
      rw [he,List.nil_append] at hd
      unfold above at he
      simpa only [above,below,List.filter_cons,decide_eq_true h,decide_eq_false h.not_ge,
        ite_true,Bool.false_eq_true,ite_false,he,List.nil_append] using congrArg (List.cons i) hd

variable {α σ : Type} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  (D : Slab.Layout α ι σ) {h : ℝ} (j : ℤ)

theorem part (hh : 0 < h) :
    above D.q D.order (lo h j - h/4) =
      above D.q D.order (hi h j + h/4) ++ block D h j := by
  let u := above D.q D.order (lo h j - h/4)
  have hs : u.Pairwise (fun i j => D.q j ≤ D.q i) := D.sorted.filter _
  have hi' : lo h j - h/4 ≤ hi h j + h/4 := by unfold lo hi;linarith
  have ha : above D.q u (hi h j + h/4) = above D.q D.order (hi h j + h/4) := by
    dsimp only [u,above]
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    by_cases he : hi h j + h/4 ≤ D.q i
    · simp [he,hi'.trans he]
    · simp [he]
  have hb : below D.q u (hi h j + h/4) = block D h j := by
    dsimp only [u,above,below,block]
    rw [List.filter_filter]
    exact List.filter_congr fun i _ => by simp [inside,Bool.and_comm]
  exact (cut_order D.q u hs _).trans (by rw [ha,hb])

theorem segment (hh : 0 < h) :
    D.order = above D.q D.order (hi h j + h/4) ++ block D h j ++
      below D.q D.order (lo h j - h/4) := by
  rw [← part D j hh]
  exact cut_order D.q D.order D.sorted _

theorem prior_eq (h : ℝ) :
    prior D h j = cover D.A (above D.q D.order (hi h j + h/4)) := by
  have hi (i : ι) : i ∈ D.order := List.mem_toFinset.mp (D.all.symm ▸ mem_univ i)
  ext a
  simp only [prior,preceding,mem_biUnion,mem_upperSet,Slab.mem_cover_iff,above,
    List.mem_filter,hi,true_and,decide_eq_true_eq]

end
end SFM.FilterPilot
