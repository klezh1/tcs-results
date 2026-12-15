module
public import SFM.EpochCountsRosterCheck

/-!
# Installation count on the actual restricted label sets

The label set and hence also the binary counter height and number of
partition passes may change at every new birth. We count the labels in
every distinct low bundle on this epoch's own set of representatives,
including proposed bundles at the final overshooting visit.
-/

@[expose] public section
namespace SFM.EpochCounts
open Finset Movement Resample Information Ticks Ticks.History Budget CenterUpdate
open scoped Classical
noncomputable section

variable {Ω T L E : Type*} [Fintype Ω] [Fintype L] [Fintype E] {H : History Ω T}
  {N n : ℕ} {U : Schedule H L E N} {X : L → Ω → Bool} {e : E} {a : Ω} {s : Scale}

namespace Roster
variable {α : Type*} [Fintype α]
  (B : Roster U X e a α) (ha : 0 < H.μ.p a) (D : Grid s n) (hn : s.n = (n:ℝ))

def seen (w : Slot D α) :=
  (range (N+1)).image (fun t =>
    (B.stack D hn).piece (decks D (B.first ha)) t w.1 w.2)

def installs :=
  ∑ w : Slot D α with D.radius w.1 ≤ s.p (-960000), ∑ F ∈ B.seen ha D hn w, (F.card : ℝ)

theorem level_size (w : Slot D α) (hw : D.radius w.1 ≤ s.p (-960000)) :
    ∑ F ∈ B.seen ha D hn w, (F.card : ℝ) ≤
      Levels.atBirth (U.run X D hn) w.1 a ((U.born e).time a) := by
  apply le_trans _ (B.size D hn w.1 N)
  rcases w with ⟨k,_ | ⟨g,f,j⟩⟩
  · have h : ∀ F ∈ B.seen ha D hn (k,none), F = ∅ := by
      intro F hF
      obtain ⟨t,_,rfl⟩ := mem_image.mp hF
      simp only [Stack.piece,ite_eq_right (not_lt.mpr hw)]
    rw [sum_eq_zero (fun F hF => by rw [h _ hF,card_empty,Nat.cast_zero])]
    exact Nat.cast_nonneg _
  · have hh := (((decks D (B.first ha)) k).counter ((B.stack D hn).grows k) g f).per_level N j
    change D.radius k ≤ s.p (-960000) at hw
    simp only [seen,Stack.piece,ite_eq_left hw,← Nat.cast_sum,Nat.cast_le]
    exact hh

theorem local_cost (hn' : 2 ≤ n) (hL : Fintype.card L = n+2)
    (hm : (matchingFactor n : ℝ)^4 ≤ s.p 1) :
    B.installs ha D hn ≤ s.p 1000 * ∑ k, Levels.atBirth (U.run X D hn) k a ((U.born e).time a) := by
  let f := fun k => Levels.atBirth (U.run X D hn) k a ((U.born e).time a)
  have hf (k : D.Radius) (_ : k ∈ univ) : 0 ≤ f k := Nat.cast_nonneg _
  have h₁ := slots_le (D := D) hn'
    ((Fintype.card_le_of_injective B.label B.label.injective).trans_eq hL) hm
  refine le_trans (b := ∑ _ : Slot D α, ∑ k, f k) ?_ ?_
  · refine le_trans (b := ∑ w : Slot D α with D.radius w.1 ≤ s.p (-960000), ∑ k, f k)
      (sum_le_sum fun w hw => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => sum_nonneg hf)
    exact (B.level_size ha D hn w (mem_filter.mp hw).2).trans (single_le_sum hf (mem_univ _))
  · rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h₁.trans (s.mono (by decide))) (sum_nonneg hf)

end Roster

namespace Schedule
variable (U : Schedule H L E N) (X : L → Ω → Bool) (D : Grid s n)
    (hn : s.n = (n:ℝ)) (start : E → Ω → Prop) (cost : E → Ω → ℝ)

/-- A cost record is either empty or obtained by running the concrete
counters on the representatives stored in this epoch. -/
def Recorded (e : E) (a : Ω) (ha : 0 < H.μ.p a) :=
  cost e a = 0 ∨ (∃ (α : Type) (_ : Fintype α) (B : Roster U X e a α),
    cost e a = B.installs ha D hn)

theorem actual_installs (hn' : 2 ≤ n) (hs : Sizes s n L D.Radius)
    (hm : (matchingFactor n : ℝ)^4 ≤ s.p 1)
    (hd : ∀ a, 0 < H.μ.p a → Marks.Distinct U.born start a)
    (hc : ∀ e a, ∀ ha : 0 < H.μ.p a, start e a → U.Recorded X D hn cost e a ha) :
    avg H.μ (fun a => ∑ e with start e a, cost e a) ≤ s.p 63776000 := by
  let M := U.run X D hn
  apply installations M hs
  intro a ha
  let f := fun t => ∑ k, Levels.atBirth M k a t
  have hf (t : ℕ) : 0 ≤ f t := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine le_trans (b := ∑ t ∈ range (N+1), s.p 1000 * f t) ?_ ?_
  · refine sum_le_sum_of_injOn (fun e => (U.born e).time a) ?_ ?_ ?_
      (fun _ _ _ => mul_nonneg (s.nn _) (hf _))
    · exact fun e he f' hf' => hd a ha e f' (mem_filter.mp he).2 (mem_filter.mp hf').2
    · intro t ht
      obtain ⟨e,_,rfl⟩ := mem_image.mp ht
      exact mem_range.mpr (Nat.lt_succ_of_le
        ((U.intervals.order _ _).trans (U.intervals.last _ _)))
    · intro e he
      rcases hc e a ha (mem_filter.mp he).2 with h|⟨α,_,B,h⟩
      · rw [h]; exact mul_nonneg (s.nn _) (hf _)
      · rw [h]
        exact B.local_cost ha D hn hn' hs.labels hm
  · rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (s.nn _)
    unfold f
    rw [sum_comm]
    exact sum_le_sum fun k _ => Levels.local_total M k a

end Schedule
end
end SFM.EpochCounts
