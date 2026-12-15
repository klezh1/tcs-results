module

public import SFM.RestrictionAuditSearchTag
public import SFM.RestrictionAuditAffinePlan

/-! # Evaluating a finite code on a signature using only paid signs -/

@[expose] public section
namespace SFM.ValueTree.Affine.Search
open Finset Kernels

variable {Q : Type} [Fintype Q] [DecidableEq Q] {d : ℕ}

def reply (F : Finset (Form Q)) (u : Tag F) (l : List Q) : Menu.Signs ↥F :=
  fun i => if ∀ j, j ∉ l → i.val.coeff j = 0 then u.1 i else (false,false)

def good (F : Finset (Form Q)) (u : Tag F) (p : Plan F Q d) : Prop :=
  ∀ j, u.2 (Transfer.run (reply F) u [] p,j) = true

instance goodDecision (F : Finset (Form Q)) (u : Tag F) (p : Plan F Q d) :
    Decidable (good F u p) := by
  unfold good
  exact inferInstance

def count (F : Finset (Form Q)) (u : Tag F) (L : List (Plan F Q d)) : ℕ :=
  (L.map fun p => if good F u p then 1 else 0).sum

variable {α : Type} [DecidableEq α] [Fintype α] (F : Finset (Form (Finset α)))
    (x : Finset α → ℝ)

theorem actual_reply (l : List (Finset α)) :
    FiniteMenu.observe F x l = reply F (tag F x) l := by
  funext i
  by_cases hs : i.val.Supported l
  · have hc : ∀ j, j ∉ l → i.val.coeff j = 0 := hs
    exact (FiniteMenu.observe_form i.property hs x).trans (ite_eq_left hc).symm
  · have hc : ¬∀ j, j ∉ l → i.val.coeff j = 0 := hs
    exact (ite_eq_right hs).trans (ite_eq_right hc).symm

theorem run_eq (p : Plan F (Finset α) d) (l : List (Finset α)) (z : Finset α → ℝ)
    (hz : ∀ q ∈ l, z q = x q) :
    (ValueTree.run x (read F l z p)).2 = Transfer.run (reply F) (tag F x) l p := by
  induction p generalizing l z with
  | output => rfl
  | query q k ih =>
    let y := Function.update z q (x q)
    have hy : ∀ a ∈ q :: l, y a = x a := by
      intro a ha
      by_cases e : a = q
      · simp [y,e]
      · rw [show y a = z a from Function.update_of_ne e _ _]
        exact hz a ((List.mem_cons.mp ha).resolve_left e)
    have he : FiniteMenu.observe F y (q :: l) = reply F (tag F x) (q :: l) :=
      (FiniteMenu.observe_congr hy).trans (actual_reply F x _)
    rw [read,ValueTree.run,Transfer.run]
    change (ValueTree.run x (read F (q :: l) y (k (FiniteMenu.observe F y (q :: l))))).2 = _
    rw [he]
    exact ih _ _ _ hy

theorem good_iff (p : Plan F (Finset α) d) :
    good F (tag F x) p ↔ IsMinimizer x (ValueTree.run x (tree F p)).2 := by
  rw [tree,run_eq F x _ _ _ (fun _ h => by cases h)]
  simp only [good,tag,decide_eq_true_eq,IsMinimizer]

theorem count_eq (L : List (Plan F (Finset α) d)) :
    count F (tag F x) L = hits (L.map (tree F)) x := by
  unfold count hits
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  by_cases h : good F (tag F x) p
  · simp only [Function.comp_apply,ite_eq_left h,ite_eq_left ((good_iff F x p).mp h)]
  · simp only [Function.comp_apply,ite_eq_right h,ite_eq_right (mt (good_iff F x p).mpr h)]

end SFM.ValueTree.Affine.Search
