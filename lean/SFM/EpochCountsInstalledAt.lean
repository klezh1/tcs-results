module

public import SFM.EpochCountsDisjoint

/-!
# Summing installation charges over one epoch

Each time is counted once. Within a slot the paid subsets are disjoint
even when the trajectory stops in the middle of an installation.
-/

@[expose] public section
namespace SFM.Prior.Control.Program
open Finset Budget Movement Resample RestrictionAudit InformationCost Information
open Ticks.History (matchingFactor)
open EpochCounts (Grid Slot decks)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι I J B : Type} [Fintype ι] [Fintype I] [Fintype B]
  {H : Ground n → Type} {s : Scale} {D : Grid s n} {ρ : Access D ι H}
  {M : Kernels.Menu (SetAt n) I J}
  {F : Program T ι B H M} {A : Review T ι H} {W : Task T ι H} {π : Input n ι}
  {a : Point ι (Reply I) B T} {t j k : ℕ} {u : Node T ι H}
  {g : Ground n} {b : ℕ} {E : Epoch g ι} {d : H g}

namespace Valid

variable (v : F.Valid A s π) (c : F.Records A π ρ) (hn : s.n = (n:ℝ))
  {K : Type} [Fintype K] {time : K → ℕ} (ht : Function.Injective time)
  (posts : ∀ i : K, F.Posting π a g b (time i))
  (Q : F.Posting π a g b t)
include v c ht Q

theorem slot_cost (w : Slot D (Index g.size)) (hw : D.radius w.1 ≤ s.p (-960000)) :
    ∑ i, (((posts i).paid ρ w).card : ℝ) ≤
    EpochCounts.Levels.atBirth ((F.table π).run (labels π) D hn) w.1 a b := by
  have hsep : ((univ : Finset K) : Set K).PairwiseDisjoint (fun i => (posts i).paid ρ w) := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne (ht.ne hne) with h|h
    · exact (posts i).apart (posts j) v c hn h w hw
    · exact ((posts j).apart (posts i) v c hn h w hw).symm
  have hus := (v.rosterAt Q.here Q.stage).size D hn w.1 T
  rw [(v.at_work Q.here Q.stage).2.1] at hus
  apply le_trans _ hus
  rw [← Nat.cast_sum,Nat.cast_le,← card_biUnion hsep]
  apply card_le_card
  intro i hi
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  exact (posts j).endpoint Q v c hn w hj

theorem same_birth (hn' : 2 ≤ n) (hm : (matchingFactor n : ℝ)^4 ≤ s.p 1) :
    ∑ i, (F (posts i).node).installed ≤ s.p 1000 *
      ∑ k, EpochCounts.Levels.atBirth ((F.table π).run (labels π) D hn) k a b := by
  let f := fun k => EpochCounts.Levels.atBirth ((F.table π).run (labels π) D hn) k a b
  have hf (k : D.Radius) (_ : k ∈ univ) : 0 ≤ f k := Nat.cast_nonneg _
  have h₁ := EpochCounts.slots_le (D := D) hn'
    ((Fintype.card_le_of_injective g.origin g.origin_injective).trans_eq
      (EpochCounts.Ground.card n)) hm
  apply le_trans (sum_le_sum fun i _ => (posts i).charge v c)
  rw [sum_comm]
  refine le_trans (b := ∑ _ : Slot D (Index g.size), ∑ k, f k) ?_ ?_
  · refine le_trans (b := ∑ w : Slot D (Index g.size) with D.radius w.1 ≤ s.p (-960000), ∑ k, f k)
      (sum_le_sum fun w hw => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => sum_nonneg hf)
    exact (v.slot_cost c hn ht posts Q w (mem_filter.mp hw).2).trans (single_le_sum hf (mem_univ _))
  · rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h₁.trans (s.mono (by decide))) (sum_nonneg hf)

end Valid
end
end SFM.Prior.Control.Program
