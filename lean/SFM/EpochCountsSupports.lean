module
public import SFM.EpochCountsMatches

/-!
# Support memberships and expirations

A support counts a label once per epoch, even when several matching
levels have selected it. The terminal proposed additions are included
even if their support is too large to install.
-/

@[expose] public section
namespace SFM.EpochCounts

open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

variable {Ω T L R E : Type*} [Fintype Ω] [Fintype R] {H : History Ω T}
  {N n : ℕ} {s : Scale} {X : L → Ω → Bool} {r : R → ℝ}

abbrev Levels (s : Scale) (H : History Ω T) (X : L → Ω → Bool)
    (E : Type*) (N n : ℕ) (r : R → ℝ) :=
  ∀ k, ListAt s H X E N n (r k)

namespace Levels
variable (M : Levels s H X E N n r)

def endpoints (k : R) (a : Ω) : Finset (ℕ × L) :=
  ((M k).pairs a).image (fun p => (p.birth, p.left)) ∪
    ((M k).pairs a).image (fun p => (p.birth, p.right))

def support (j : R) (a : Ω) : Finset (ℕ × L) :=
  (univ.filter fun k => r j ≤ r k).biUnion (fun k => endpoints M k a)

def size (j : R) (a : Ω) := ((support M j a).card : ℝ)

def atBirth (j : R) (a : Ω) (t : ℕ) :=
  (((support M j a).filter fun z => z.1 = t).card : ℝ)

theorem size_bound (j : R) (a : Ω) :
    size M j a ≤ ∑ k with r j ≤ r k, 2 * (M k).size a := by
  have h (k : R) : (endpoints M k a).card ≤ 2 * ((M k).pairs a).card :=
    (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq
      (two_mul _).symm)
  unfold size support ListAt.size
  exact_mod_cast (card_biUnion_le.trans (sum_le_sum fun k _ => h k))

theorem local_total (j : R) (a : Ω) :
    ∑ t ∈ range (N + 1), atBirth M j a t ≤ size M j a := by
  unfold atBirth size
  simp only [card_filter, Nat.cast_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _z ∈ support M j a, (1 : ℝ) := by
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
    _ = _ := by simp

/-- A support violates its radius-dependent cap, before division. -/
def over (a : Ω) (t : ℕ) := ∃ j, 1 < s.p 16 * (r j)^2 * atBirth M j a t

def expirations (a : Ω) :=
  ∑ t ∈ range (N + 1), flag (fun b => over M b t) a

theorem expiration_charge (a : Ω) :
    expirations M a ≤ s.p 16 * ∑ j, (r j)^2 * size M j a := by
  calc
    _ ≤ ∑ t ∈ range (N + 1), ∑ j, s.p 16 * (r j)^2 * atBirth M j a t := by
      refine sum_le_sum fun t _ => ?_
      have h (j : R) (_ : j ∈ univ) : 0 ≤ s.p 16 * (r j)^2 * atBirth M j a t :=
        mul_nonneg (mul_nonneg (s.nn _) (sq_nonneg _)) (Nat.cast_nonneg _)
      by_cases he : over M a t
      · rw [flag, ite_eq_left he]
        obtain ⟨j, hj⟩ := he
        exact hj.le.trans (single_le_sum h (mem_univ j))
      · rw [flag, ite_eq_right he]
        exact sum_nonneg h
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (local_total M j a)
        (mul_nonneg (s.nn _) (sq_nonneg _))

theorem avg_bound (j : R) :
    avg H.μ (size M j) ≤ ∑ k with r j ≤ r k, 2 * avg H.μ (M k).size := by
  refine (avg_mono H.μ (fun a _ => size_bound M j a)).trans_eq ?_
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun a _ => by ring

variable [Fintype L]

theorem weighted (hn : 1 ≤ n) (hL : Fintype.card L = n + 2)
    (hs : s.n = (n : ℝ)) (j : R) :
    (r j)^2 * avg H.μ (size M j) ≤
      Fintype.card R * (2 * matchingFactor n * s.p 32000008) := by
  refine (mul_le_mul_of_nonneg_left (avg_bound M j) (sq_nonneg _)).trans ?_
  rw [mul_sum]
  refine le_trans (b := ∑ _k : R, 2 * matchingFactor n * s.p 32000008) ?_
    (by rw [sum_const, card_univ, nsmul_eq_mul])
  refine le_trans (b := ∑ k with r j ≤ r k, 2 * matchingFactor n * s.p 32000008)
    (sum_le_sum fun k hk => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => mul_nonneg (by positivity) (s.nn _))
  have hh := pow_le_pow_left₀ (M j).positive.le (mem_filter.mp hk).2 2
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hh (avg_nonneg H.μ (M k).size_nonneg)).trans
      ((M k).scaled hn hL hs)) (by norm_num)

/-- The factor from all support levels is charged only twice, once for
the cap under test and once for the larger matching level. -/
theorem expiration_bound (hn : 1 ≤ n) (hL : Fintype.card L = n + 2)
    (hs : s.n = (n : ℝ)) :
    avg H.μ (expirations M) ≤
      (2 * (Fintype.card R : ℝ)^2 * matchingFactor n) * s.p 32000024 := by
  have h := avg_mono H.μ (fun a _ => expiration_charge M a)
  rw [avg_scale, avg_sum] at h
  simp only [avg_scale] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun j _ => weighted M hn hL hs j) (s.nn _)).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul,
    show s.p 32000024 = s.p 16 * s.p 32000008 by rw [s.mul]; rfl]
  ring

def high (a : Ω) := ∑ j with s.p (-960000) < r j, size M j a

theorem high_bound (hn : 1 ≤ n) (hL : Fintype.card L = n + 2)
    (hs : s.n = (n : ℝ)) :
    avg H.μ (high M) ≤ (2 * (Fintype.card R : ℝ)^2 * matchingFactor n) * s.p 33920008 := by
  have h : avg H.μ (high M) =
      ∑ j with s.p (-960000) < r j, avg H.μ (size M j) := by
    simp only [avg, high, mul_sum]
    rw [sum_comm]
  apply le_of_mul_le_mul_left _ (pow_pos (s.positive (-960000)) 2)
  rw [h, mul_sum]
  refine le_trans (b := ∑ _j : R, Fintype.card R * (2 * matchingFactor n * s.p 32000008)) ?_ ?_
  · refine le_trans (b := ∑ j with s.p (-960000) < r j,
        Fintype.card R * (2 * matchingFactor n * s.p 32000008))
      (sum_le_sum fun j hj => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (s.nn _)))
    have hh := pow_le_pow_left₀ (s.nn _) (mem_filter.mp hj).2.le 2
    exact (mul_le_mul_of_nonneg_right hh
      (avg_nonneg H.μ (fun _ => Nat.cast_nonneg _))).trans (weighted M hn hL hs j)
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm (s.p (-960000)^2),
      sq (s.p (-960000)), s.mul, s.mul]
    rw [show ((-960000:ℤ) + -960000 + 33920008) = 32000008 by decide]
    apply le_of_eq
    ring

variable [Fintype E]

/-- All low-support installs have one of these memberships. Their
multiplicity will be bounded by the levels of a binary counter. -/
theorem memberships (hn : 1 ≤ n) (hL : Fintype.card L = n + 2)
    (hs : s.n = (n : ℝ)) (hfactor : (matchingFactor n : ℝ) ≤ s.p 1) :
    avg H.μ (fun a => ∑ j, size M j a) ≤ 2 * (Fintype.card R : ℝ)^2 * s.p 63745000 := by
  rw [avg_sum]
  calc
    _ ≤ ∑ _j : R, ∑ _k : R, 2 * s.p 63745000 := by
      refine sum_le_sum fun j _ => (avg_bound M j).trans ?_
      refine le_trans (b := ∑ k with r j ≤ r k, 2 * s.p 63745000)
        (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ((M k).uniform hn hL hs hfactor)
          (by norm_num)) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun _ _ _ => mul_nonneg (by norm_num) (s.nn _))
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

end Levels
end
end SFM.EpochCounts
