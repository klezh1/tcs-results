module
public import SFM.EpochCountsRemoved

/-!
# Counting actual marked labels

Removed-band slots include exceptional pairs and pairs with large
rejected mass, with separate slots for comparisons against fixed bits.
The set of endpoints of all activated slots therefore contains the
exceptional cover. A label is counted at most once per epoch, even
when it enters several sets on the same visit.
-/

@[expose] public section
namespace SFM.EpochCounts

open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

variable {Ω T L R E J I Z : Type*} [Fintype Ω] [Fintype R] [Fintype L]
  {H : History Ω T} {N n : ℕ} {s : Scale} {X : L → Ω → Bool} {r : R → ℝ}

/-- Numerical size requirements for the dyadic level list, independent
of the observation history. -/
structure Sizes (s : Scale) (n : ℕ) (L R : Type*) [Fintype L] [Fintype R] : Prop where
  hn : 1 ≤ n
  actual : s.n = (n : ℝ)
  labels : Fintype.card L = n + 2
  factor : (matchingFactor n : ℝ) ≤ s.p 1
  levels : 2 * (Fintype.card R : ℝ)^2 ≤ s.p 1
  product : 2 * (Fintype.card R : ℝ)^2 * matchingFactor n ≤ s.p 1 / 4

variable [Fintype E] [Fintype J] [Fintype I]
  {loss : E → Ω → Prop} {M : Levels s H X E N n r}

/-- The bad mass supplied by excluded worlds is charged at the actual
activation times, not at the birth of the epoch. -/
structure Marks (M : Levels s H X E N n r) (loss : E → Ω → Prop)
    (J I Z : Type*) [Fintype I] where
  fresh : Ω → Finset (MatchedPair L)
  matching : ∀ a, 0 < H.μ.p a → EpochMatching (fresh a)
  moved : ∀ a, 0 < H.μ.p a → ∀ p ∈ fresh a,
    H.Moved X N (1 / (n : ℝ)^3) (s.p (-960000)) a p
  band : ∀ e, J → RemovedBand H.μ I Z s (loss e)
  first : E → J → I → Ω → ℕ × L
  second : E → J → I → Ω → ℕ × L
  zeros : Ω → Finset (ℕ × L)

namespace Marks
variable (A : Marks M loss J I Z)

/-- Active band endpoints, tagged by the epoch birth. Duplication of a
real endpoint permits a comparison to a fixed bit without marking it. -/
def rejected (a : Ω) : Finset (ℕ × L) :=
  univ.biUnion fun e => univ.biUnion fun j =>
    (univ.filter fun i => (A.band e j).choices.active i a).biUnion
      fun i => {A.first e j i a, A.second e j i a}

def moving (a : Ω) : Finset (ℕ × L) :=
  ((A.fresh a).image fun p => (p.birth, p.left)) ∪
    ((A.fresh a).image fun p => (p.birth, p.right))

def large (a : Ω) : Finset (ℕ × L) :=
  (univ.filter fun j => s.p (-960000) < r j).biUnion fun j => Levels.support M j a

def labels (a : Ω) : Finset (ℕ × L) :=
  (large (M := M) a ∪ A.moving a) ∪ (A.rejected a ∪ A.zeros a)

def Covered : Prop :=
  ∀ a, 0 < H.μ.p a → Nonempty (ZeroClasses (A.rejected a) (A.zeros a))

omit [Fintype R] [Fintype L] in
theorem rejected_count (a : Ω) : ((A.rejected a).card : ℝ) ≤ 2 * tally A.band a := by
  unfold rejected tally
  rw [mul_sum]
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun e _ => ?_
  rw [mul_sum]
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [Epoch.Selections.tally, flag, mul_sum, mul_one, ← sum_filter]
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  exact_mod_cast card_le_two

omit [Fintype R] [Fintype L] [Fintype E] [Fintype J] in
theorem moving_count (a : Ω) : ((A.moving a).card : ℝ) ≤ 2 * (A.fresh a).card := by
  exact_mod_cast (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq
    (two_mul _).symm)

omit [Fintype L] [Fintype E] in
theorem large_count (a : Ω) : ((large (M := M) a).card : ℝ) ≤ Levels.high M a := by
  unfold large Levels.high Levels.size
  exact_mod_cast card_biUnion_le

omit [Fintype L] in
theorem marked_count (hc : A.Covered) (a : Ω) (ha : 0 < H.μ.p a) :
    ((A.labels a).card : ℝ) ≤ Levels.high M a + 2 * (A.fresh a).card + 6 * tally A.band a := by
  have hz := (hc a ha).some.bound
  have hh : (A.labels a).card ≤
      ((large (M := M) a).card + (A.moving a).card) +
      ((A.rejected a).card + 2 * (A.rejected a).card) :=
    (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _)
      ((card_union_le _ _).trans (Nat.add_le_add le_rfl hz)))
  have hh' : ((A.labels a).card : ℝ) ≤
      ((large (M := M) a).card + ((A.moving a).card : ℝ)) +
      ((A.rejected a).card + 2 * ((A.rejected a).card : ℝ)) := by exact_mod_cast hh
  linarith only [hh', large_count (M := M) a, A.moving_count a, A.rejected_count a]

omit [Fintype E] [Fintype J] in
theorem fresh_expected (hs : Sizes s n L R) :
    avg H.μ (fun a => ((A.fresh a).card : ℝ)) ≤ s.p 33920001 := by
  have hη : s.p (-960000) ≤ 1 := (s.small (by decide)).trans (by norm_num)
  refine (H.matching_application X N A.fresh hs.hn hs.labels
    (s.positive _) hη A.matching A.moved).trans ?_
  rw [div_le_iff₀ (sq_pos_of_pos (s.positive _)), sq, s.mul, s.mul, ← hs.actual, ← s.unit]
  exact s.combine hs.factor (by decide)

omit [Fintype E] in
theorem high_expected (hs : Sizes s n L R) : avg H.μ (Levels.high M) ≤ s.p 33920009 :=
  (Levels.high_bound M hs.hn hs.labels hs.actual).trans
    ((mul_le_mul_of_nonneg_right (le_trans hs.product
      (by linarith only [s.nn 1] : s.p 1 / 4 ≤ s.p 1)) (s.nn _)).trans_eq (s.mul _ _))

/-- No estimate of the total rejection probability is used here. This
is needed before applying the feedback inequality for epoch starts. -/
theorem expected (hs : Sizes s n L R) (hJ : (Fintype.card J : ℝ) ≤ s.p 1000)
    (hc : A.Covered) :
    avg H.μ (fun a => ((A.labels a).card : ℝ)) ≤
      s.p 33920100 + s.p 32963000 * removed H.μ loss := by
  have h := avg_mono H.μ (A.marked_count hc)
  rw [avg_add, avg_add, avg_scale, avg_scale] at h
  refine h.trans (add_le_add ?_ ?_)
  · linarith only [high_expected (M := M) hs, A.fresh_expected hs,
      s.mono (show (33920001:ℤ) ≤ 33920009 by decide),
      s.step_le (show (33920009:ℤ) < 33920100 by decide), s.nn 33920009]
  · have hscale : 6 * s.p 32962001 ≤ s.p 32963000 :=
      (mul_le_mul_of_nonneg_right (by norm_num : (6:ℝ) ≤ 32) (s.nn _)).trans
        (s.step_le (by decide))
    exact (mul_le_mul_of_nonneg_left (tally_expected A.band hJ) (by norm_num : (0:ℝ) ≤ 6)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hscale (removed_nn _ _))

def atBirth (a : Ω) (t : ℕ) := (((A.labels a).filter fun z => z.1 = t).card : ℝ)

def expirations (a : Ω) :=
  ∑ t ∈ range (N+1), flag (fun c => s.p 2240000 < A.atBirth c t) a

omit [Fintype L] in
theorem charge (a : Ω) :
    s.p 2240000 * A.expirations a ≤ ((A.labels a).card : ℝ) := by
  rw [expirations, mul_sum]
  calc
    _ ≤ ∑ t ∈ range (N+1), A.atBirth a t := by
      refine sum_le_sum fun t _ => ?_
      rw [flag]
      split
      · next ht => simpa only [mul_one] using ht.le
      · rw [mul_zero]; exact Nat.cast_nonneg _
    _ ≤ _ := by
      unfold atBirth
      simp only [card_filter, Nat.cast_sum]
      rw [sum_comm]
      refine le_trans (b := ∑ _z ∈ A.labels a, (1:ℝ)) ?_ (by simp)
      refine sum_le_sum fun z _ => ?_
      simp only [Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
      by_cases hz : z.1 ∈ range (N + 1)
      · rw [sum_eq_single_of_mem z.1 hz]
        · simp
        · intro t _ ht
          simp [Ne.symm ht]
      · rw [sum_eq_zero]
        · norm_num
        intro t ht
        have hn : z.1 ≠ t := fun he => hz (he.symm ▸ ht)
        simp only [ite_eq_right hn]

theorem expiration_bound (hs : Sizes s n L R) (hJ : (Fintype.card J : ℝ) ≤ s.p 1000)
    (hc : A.Covered) :
    avg H.μ A.expirations ≤ s.p 31680100 + s.p 30723000 * removed H.μ loss := by
  have h := (avg_mono H.μ (fun a _ => A.charge a)).trans (A.expected hs hJ hc)
  rw [avg_scale] at h
  apply le_of_mul_le_mul_left _ (s.positive 2240000)
  rw [mul_add, s.mul, ← mul_assoc, s.mul]
  exact h

end Marks
end
end SFM.EpochCounts
