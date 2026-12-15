module

public import SFM.InternalPricePilotRoute

/-!
# A weighted identity for every key in a pilot phase

The weight function can distinguish predecessor sets as well as both
atom labels. This distinction is needed when two visits to the same
ordered pair of atoms occur at different physical prefixes.
-/

@[expose] public section
namespace SFM.InternalPrice.PilotRoute
open Finset Interleave PriceTransport
open scoped Classical
noncomputable section

variable {α ι : Type*} (g : Key α ι → ℝ)

def fee (l : List (Key α ι)) := (l.map g).sum

theorem fee_cons (k : Key α ι) (l : List (Key α ι)) :
    fee g (k :: l) = g k + fee g l := by simp [fee]

theorem fee_append (a b : List (Key α ι)) :
    fee g (a ++ b) = fee g a + fee g b := by simp [fee]

theorem fee_back (l : List (Key α ι)) : fee g (backwards l) = fee (g ∘ flip) l := by
  simp [fee, backwards, List.map_reverse]

theorem fee_visits [Fintype α] [Fintype ι] (l : List (Key α ι)) :
    fee g l = ∑ k, visits l k * g k := by
  induction l with
  | nil => simp [fee, visits]
  | cons k l ih =>
    simp only [fee_cons, ih, visits, add_mul, ite_mul, one_mul, zero_mul,
      sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

variable [DecidableEq α] (A : ι → Finset α) (P : Finset α)

theorem fee_shift (j : ι) (l : List ι) :
    fee g (shift A j P l) = scan A (fun Q i => g (Q,j,i)) P l := by
  induction l generalizing P with
  | nil => rfl
  | cons i l ih => rw [shift, fee_cons, ih, scan]

variable [DecidableEq ι] (m : ι → Bool)

theorem fee_separate {l : List ι} (hl : l.Nodup) :
    fee g (separate A m P l) =
      grid A (inversions (fun Q i j => g (Q,j,i)) l) P
        (l.filter m) (l.filter (fun i => !m i)) := by
  induction l generalizing P with
  | nil => rfl
  | cons k l ih =>
    obtain ⟨hk, hl⟩ := List.nodup_cons.mp hl
    have hn (e : ι → Bool) : k ∉ l.filter e := fun h => hk (List.mem_of_mem_filter h)
    have hg := grid_inversions_cons A (fun Q i j => g (Q,j,i)) (P ∪ A k)
      (l := l) (hn m) (hn (fun i => !m i))
    cases he : m k with
    | true =>
      simp only [separate, List.filter_cons, he, ↓reduceIte, Bool.not_true,
        Bool.false_eq_true, List.append_nil]
      rw [grid_cons_left, hg, ih _ hl]
      rw [scan_eq_zero A P (fun _ _ _ => by simp [inversions]), zero_add]
    | false =>
      simp only [separate, List.filter_cons, he, ↓reduceIte, Bool.not_false, Bool.false_eq_true]
      rw [grid_cons_right, hg, fee_append, ih _ hl, fee_shift, add_comm]
      refine congrArg (· + _) (scan_congr A P ?_)
      intro Q i hi
      have hki : k ≠ i := by rintro rfl; exact hn m hi
      simp [inversions, List.idxOf_cons_ne l hki]

theorem fee_phase {ws : List (List ι)} (hl : ws.flatten.Nodup) :
    fee g (phase A m P ws) = grid A (within (fun Q i j => g (Q,j,i)) ws)
      P (Pass.front ws m) (Pass.back ws m) := by
  unfold Pass.front Pass.back
  induction ws generalizing P with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatten_cons] at hl
    obtain ⟨hw,ht,hd⟩ := List.nodup_append.mp hl
    rw [phase, fee_append, fee_separate g A P m hw, ih _ ht, List.flatten_cons,
      grid_within_cons A _ P m (List.disjoint_iff_ne.mpr hd)]

end
end SFM.InternalPrice.PilotRoute
