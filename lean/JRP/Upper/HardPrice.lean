module

public import JRP.Upper.Labels
public import JRP.Upper.Paths
public import JRP.Upper.Paid

/-!
The hard part of a median path uses the last date of the left child.
This date immediately precedes the emission site, so the entire emission
can move there without increasing its price. The remaining mass is light.
-/

@[expose] public section

namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {x : Table ι} {m : ι → ℕ}

/-- Move the whole vector to the predecessor of its site. Only internal
nodes are needed for the hard part, but including leaves also gives an upper bound. -/
private def moved (h K : ℕ) (x : Table ι) (d c t : ℕ) : Vec ι :=
  if site h d c - 1 = t then emit h K (times 2 x) d c else 0

private theorem eval_sum (S : Finset ℕ) (v : ℕ → Vec ι) (i : ι) :
    (∑ d ∈ S, v d) i = ∑ d ∈ S, v d i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert d S hd ih => simp only [sum_insert hd, Pi.add_apply, ih]

private theorem hard_le_moved (h K : ℕ) (x : Table ι) (m : ι → ℕ)
    (hm : ∀ i, m i < 2^h) (t : ℕ) (i : ι) :
    hardX h K x m t i ≤
      (∑ d ∈ range (h+1), ∑ c ∈ range (2^d), moved h K x d c t) i := by
  simp only [hardX, eval_sum]
  refine sum_le_sum fun d _ => ?_
  split
  · rename_i ha
    have hsite : site h d (idx h d (m i)) - 1 = t := by
      rw [site, ite_eq_left ha.1.1, ← left_child_end, Nat.add_sub_cancel, ← ha.2]
      change _ = right h (d+1) (idx h (d+1) (m i))
      rw [ha.1.2]
    have hc := mem_range.mpr (idx_lt ha.1.1.le (hm i))
    refine le_trans ?_ (single_le_sum (f := fun c => moved h K x d c t i)
      (fun _ _ => Nat.zero_le _) hc)
    rw [moved, ite_eq_left hsite]
    exact le_rfl
  · exact Nat.zero_le _

private theorem moved_price [Fintype ι] [DecidableEq ι] {g : Series ι}
    (hg : Chrono g) (h K : ℕ) (x : Table ι) (d c : ℕ) :
    (∑ t ∈ range (2^h), lov (g t) (moved h K x d c t)) ≤
      lov (g (site h d c)) (emit h K (times 2 x) d c) := by
  have hval (t : ℕ) : lov (g t) (moved h K x d c t) =
      if site h d c - 1 = t then
        lov (g (site h d c - 1)) (emit h K (times 2 x) d c) else 0 := by
    unfold moved
    split
    · subst t
      rfl
    · exact lov_zero (hg.ok t)
  simp only [hval, sum_ite_eq]
  split
  · exact lov_earlier hg (Nat.sub_le _ _) _
  · exact Nat.zero_le _

theorem hard_price [Fintype ι] [DecidableEq ι] {g : Series ι}
    (hg : Chrono g) (h K : ℕ) (x : Table ι) (m : ι → ℕ)
    (hm : ∀ i, m i < 2^h) :
    frac (2^h) g (hardX h K x m) ≤ 2 * frac (2^h) g x := by
  calc
    _ ≤ ∑ t ∈ range (2^h), ∑ d ∈ range (h+1), ∑ c ∈ range (2^d),
          lov (g t) (moved h K x d c t) := by
      refine sum_le_sum fun t _ => ?_
      refine (lov_mono (hg.ok t) (hard_le_moved h K x m hm t)).trans ?_
      refine (lov_many (hg.ok t) _ _).trans (sum_le_sum fun d _ => ?_)
      exact lov_many (hg.ok t) _ _
    _ ≤ ∑ d ∈ range (h+1), ∑ c ∈ range (2^d),
          lov (g (site h d c)) (emit h K (times 2 x) d c) := by
      rw [sum_comm]
      refine sum_le_sum fun d _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun c _ => moved_price hg h K x d c
    _ ≤ frac (2^h) g (times 2 x) := tree_price hg _ _ _
    _ = _ := frac_times hg _ _ _

theorem hard_legal {h K t : ℕ} {i : ι} (_ht : t < 2^h)
    (hp : 0 < hardX h K x m t i) : Anc h (m i) t := by
  unfold hardX at hp
  obtain ⟨d, _, hn⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  split at hn
  · rename_i ha
    rw [← ha.2]
    refine ⟨h - (d+1), Nat.sub_le _ _, ?_⟩
    exact Nat.sub_add_cancel
      (Nat.mul_pos (Nat.succ_pos (idx h (d+1) (m i))) (width_pos h (d+1)))
  · exact (hn rfl).elim

theorem split_total {h K U : ℕ} {i : ι}
    (hU : h+1 ≤ U) (hp : OnPath h K x m i) (hx : total (2^h) x i = K) :
    total U (lightX h K x m) i + total (2^h) (hardX h K x m) i = K := by
  have hpad : total (h+1) (lightX h K x m) i = total U (lightX h K x m) i := by
    apply sum_subset (range_mono hU)
    intro d _ hd
    have hdh : ¬d ≤ h := fun he => hd (mem_range.mpr (Nat.lt_succ_of_le he))
    simp [lightX, mask, depthX, hdh]
  rw [← hpad]
  refine Eq.trans ?_ (trace_total hp hx)
  unfold total mass hardX
  rw [sum_comm (s := range (2^h)), ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hdh : d ≤ h := Nat.le_of_lt_succ (mem_range.mp hd)
  by_cases ha : goRight h d (m i)
  · have ht : recover h m (fun _ => true) d i ∈ range (2^h) :=
      cell_sub ha.1 (idx_lt ha.1 hp.1) (right_mem _ _ _)
    simp [lightX, mask, ha, ht]
  · simp [lightX, mask, depthX, hdh, ha]

end
end JRP.Upper
