module
public import SFM.EpochCountsMarking

/-!
# Recovering the local epoch ledger inside a global prefix

The global ledger is convenient for pricing births. At run time a
fresh ledger suffices. This equivalence uses the tie break in the
greedy matching and holds even when many stale edges remain in the
global log.
-/

@[expose] public section
namespace SFM.EpochCounts
open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

variable {Ω T L E R : Type*} [Fintype Ω] {H : History Ω T} {N : ℕ}

namespace Ledger
variable (P : Ledger L R) (b : ℕ)

def part : Ledger L R := fun k => Selection.part b (P k)

theorem extend_part (s : Scale) (r : R → ℝ) (t : ℕ) (B : Launch L) (h : B.time = b)
    (y : Readout L) :
    (P.after s r t (some B) y).part b = (P.part b).after s r t (some B) y := by
  funext k
  apply Selection.part_extend
  intro p hp
  obtain ⟨_,_,rfl⟩ := mem_image.mp hp
  exact h

theorem support_part [Fintype L] [Fintype R] (r : R → ℝ) (k : R) (t : ℕ) :
    (P.part b).support r k b t = P.support r k b t := by
  ext i
  rw [mem_support,mem_support]
  constructor
  · rintro ⟨j,hj,p,hp,ht,hi⟩
    exact ⟨j,hj,p,(mem_filter.mp hp).1,ht,hi⟩
  · rintro ⟨j,hj,p,hp,ht,hi⟩
    exact ⟨j,hj,p,mem_filter.mpr ⟨hp,ht⟩,ht,hi⟩

end Ledger

namespace Schedule
variable [Fintype E] (U : Schedule H L E N) (X : L → Ω → Bool) (s : Scale)
  (r : R → ℝ) (a : Ω)

theorem empty_prefix (b : ℕ) :
    (U.archive X s r (b+1) a).part b = Ledger.empty := by
  funext k
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp,hb⟩ := mem_filter.mp hp
  obtain ⟨ht,hq,_⟩ := (U.offers s X (r k)).offered hp
  obtain ⟨e,he,q,_,_,_,hh⟩ := (U.in_batch s X).mp hq
  have h : (U.born e).time a = p.birth := congrArg MatchedPair.birth hh
  exact (Nat.le_of_lt_succ ht).not_gt ((h.trans hb).symm.trans_lt he.1)

theorem unchanged {t u : ℕ} (htu : t ≤ u) (hb : ∀ j, t ≤ j → j < u → ¬ U.check j a) :
    U.archive X s r u a = U.archive X s r t a := by
  induction u,htu using Nat.le_induction with
  | base => rfl
  | succ u h ih =>
    have hh : U.launch X u a = none :=
      dite_eq_right (fun ⟨_,he⟩ => hb _ h (Nat.lt_succ_self _) he.2.2)
    rw [← U.step,hh]
    exact ih (fun j hj hu => hb j hj (Nat.lt_succ_of_lt hu))

end Schedule

namespace Marking.Program
variable {U : Schedule H L E N} (P : Program U) (s : Scale) (X : L → Ω → Bool)
  (z : Bool → L) (e : E) (a : Ω)

def sheet (t : ℕ) (m : Test) := (P.offers s X z e m).state a t

theorem chosen (t : ℕ) (m : Test) :
    P.sheet s X z e a (t+1) m = Selection.extend (P.sheet s X z e a t m)
      (if P.awake e t a then batch s z (U.notice X a e) (P.row X e t a) t m else ∅) := rfl

theorem no_step {t : ℕ} (h : ¬P.awake e t a) :
    P.sheet s X z e a (t+1) = P.sheet s X z e a t := by
  funext m
  rw [P.chosen,ite_eq_right h]
  have hh := (Selection.possible (P.sheet s X z e a t m) ∅).choose_spec
  exact Subset.antisymm (hh.2.1.trans (by simp)) hh.1

theorem unchanged {t u : ℕ} (htu : t ≤ u)
    (hb : ∀ j, t ≤ j → j < u → ¬ P.awake e j a) :
    P.sheet s X z e a u = P.sheet s X z e a t := by
  induction u,htu using Nat.le_induction with
  | base => rfl
  | succ u h ih =>
    rw [P.no_step s X z e a (hb _ h (Nat.lt_succ_self _))]
    exact ih (fun j hj hu => hb j hj (Nat.lt_succ_of_lt hu))

end Marking.Program
end
end SFM.EpochCounts
