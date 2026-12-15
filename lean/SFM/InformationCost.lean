module

public import SFM.InformationCostScales

/-!
# From local experiment gains to the test account

The underlying law is the ordinary one, including observations that can
terminate the analysis. Erased epochs are counted once, even if their
removal is recorded at many scales. The estimates use no prior upper
bound on the expected number of such epochs.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Real Budget Resample Movement Ticks Information
open scoped Classical

noncomputable section

variable {n C N : ℕ} {L Ω T ι ε Y : Type*} [Fintype L] [Fintype Ω]
    {H : History Ω T} {X : L → Ω → Bool}

/-- The only numerical conditions on a run used by the entropy estimate. -/
structure Bounds (s : Scale) (L : Type*) [Fintype L] (n C N : ℕ) : Prop where
  actual : s.n = n
  positive : 2 ≤ n
  labels : Fintype.card L ≤ 2 * n
  horizon : N ≤ n^C
  large : 14 * logs n C ^ 3 ≤ s.p 1

variable {s : Scale}

theorem Bounds.n_pos (F : Bounds s L n C N) : 0 < s.n := by
  rw [F.actual]
  exact_mod_cast (show 0 < n by have := F.positive; omega)

private theorem Bounds.size_le (F : Bounds s L n C N) :
    Journal.size L ≤ 8 * s.n * logs n C := by
  unfold Journal.size
  have hc : (Fintype.card L : ℝ) ≤ 2 * s.n := by rw [F.actual]; exact_mod_cast F.labels
  have hn := F.n_pos
  have hl := label_log_le (C := C) F.positive F.labels
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4)) hl
    (by positivity) (by positivity)).trans_eq (by ring)

private theorem Bounds.huber_le (F : Bounds s L n C N) :
    (Fintype.card L : ℝ)^2 / s.n ≤ 4 * s.n := by
  have hc : (Fintype.card L : ℝ) ≤ 2 * s.n := by rw [F.actual]; exact_mod_cast F.labels
  rw [div_le_iff₀ F.n_pos]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2).trans_eq ?_
  ring

private theorem sum_log_terms {x w a z h : ℝ} (hx : 1 ≤ x) (hw : 1 ≤ w)
    (ha : a ≤ 1) (hz : z ≤ x) (hz' : 0 ≤ z) (hh : h ≤ 8 * w * x + w) :
    a + z * h ≤ 10 * x^2 * w := by
  have hx0 : 0 ≤ x := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hxw := mul_le_mul_of_nonneg_right hx hw0
  have hx2w := mul_le_mul_of_nonneg_right hx (mul_nonneg hx0 hw0)
  have hzh := mul_le_mul_of_nonneg_left hh hz'
  have hzh' := mul_le_mul_of_nonneg_right hz (show 0 ≤ 8 * w * x + w by positivity)
  linarith only [ha, hw, hxw, hx2w, hzh, hzh']

/-- Normalize the bound for the combined entropy and Huber charges.
The quantity B is a free nonnegative expected erasure count. -/
theorem budget_le (F : Bounds s L n C N) {B : ℝ} (hB : 0 ≤ B) :
    (∑ l : Levels n, (((N : ℝ) * (2 * pad n C)) / unit l +
      log (1 / pad n C) * (Journal.size L + B / s.p (-31360000)))) +
        (Fintype.card L : ℝ)^2 / s.n ≤
      s.p 1 * (s.p 32000000 + s.p 31360000 * B) := by
  let w := s.n + s.p 31360000 * B
  let x := logs n C
  have hsw : s.n ≤ w := le_add_of_nonneg_right (mul_nonneg (s.nn _) hB)
  have hw : 1 ≤ w := s.one_le.trans hsw
  have hx : 1 ≤ x := logs_ge F.positive
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hw0 : 0 ≤ w := zero_le_one.trans hw
  have hdiv : B / s.p (-31360000) = s.p 31360000 * B := by
    rw [div_eq_iff (s.positive _).ne', mul_right_comm, s.mul,
      show (31360000:ℤ) + -31360000 = 0 by decide, s.pzero, one_mul]
  have hm : Journal.size L + B / s.p (-31360000) ≤ 8 * w * x + w := by
    rw [hdiv]
    exact add_le_add (F.size_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsw (by norm_num)) hx0))
      (le_add_of_nonneg_left F.n_pos.le)
  have hlo := log_nonneg ((one_le_div (pad_pos (C := C) F.positive)).mpr (pad_le F.positive))
  have hs (l : Levels n) :
      (N : ℝ) * (2 * pad n C) / unit l +
        log (1 / pad n C) * (Journal.size L + B / s.p (-31360000)) ≤ 10*x^2*w :=
    sum_log_terms hx hw (padding_cost F.positive F.horizon l) (log_pad_le F.positive) hlo hm
  have hsum := sum_le_sum (s := univ) (fun l _ => hs l)
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_right (levels_le (C := C) F.positive)
    (by positivity))
  have hw' : w ≤ x^3 * w := le_mul_of_one_le_left hw0 (one_le_pow₀ hx)
  rw [s.unit]
  change _ ≤ s.p 1 * w
  apply le_trans _ (mul_le_mul_of_nonneg_right F.large hw0)
  change _ ≤ 14*x^3*w
  change _ ≤ x * (10*x^2*w) at hsum'
  linarith only [hsum', F.huber_le, hsw, hw']

variable [Fintype ι] [Fintype ε]
    (J : ∀ l : Levels n, Journal H X N (unit l)) (erase : ε → Ω → Option ℕ)

/-- The graph condition is on the batch insertion history. The erasing
slots of every journal are charged to one common list of epoch removals. -/
structure Registered (s : Scale) : Prop where
  graph : ∀ l a, 0 < H.μ.p a → Crossing.History univ ((J l).edges a N)
  removed : ∀ l t, t < N → ∀ a, (J l).erased t a →
    s.p (-31360000) ≤ unit l ∧ ∃ e, erase e a = some t

/-- Endpoints can touch but the active transitions are disjoint. -/
structure Intervals (N : ℕ) (u v : ι → Stop H) : Prop where
  order : ∀ i a, (u i).time a ≤ (v i).time a
  last : ∀ i a, (v i).time a ≤ N
  disjoint : Separate H u v

variable (F : Bounds s L n C N) (hj : Registered J erase s) {b : ℝ}
    (u v : ι → Stop H) (hv : Intervals N u v)

include F hj hv in
/-- The fixed-record comparison budget before the feedback calculation. -/
theorem combined_le (hb : 0 < b) :
    ∑ i, avg H.μ (Journal.comparison unit J b s.n (u i) (v i)) ≤
      s.p 1 * (s.p 32000000 + s.p 31360000 * Journal.erasureMass H erase) := by
  have hB : 0 ≤ Journal.erasureMass H erase := sum_nonneg fun _ _ => prob_nonneg H.μ.nonneg _
  exact (Journal.combined erase unit J unit_pos (s.positive (-31360000)) F.n_pos hb
    (pad_pos (C := C) F.positive) (pad_le F.positive)
    hj.graph hj.removed u v hv.order hv.last hv.disjoint).trans (budget_le F hB)

theorem reciprocal (s : Scale) : s.p 31999936 * (s.p 64 / s.n) = 1 := by
  rw [← mul_div_assoc, s.mul, show (31999936:ℤ) + 64 = 32000000 by decide, s.unit]
  exact div_self (zero_lt_one.trans_le s.one_le).ne'

include F hj hv in
/-- A paid test gets credit only for its recorded answers under the
ordinary law at its start. Its label type and experiment may vary across
the nodes of the analysis tree. A proposed experiment with zero allowance
requires no lower bound. -/
theorem tests_le (hb : 0 < b) (Q : ι → Ω → ℝ)
    (profit : ∀ i a, ∀ ha : 0 < H.μ.p a, 0 < Q i a →
      ∃ (Y : Type*) (trial : Ω → Y), SameAt (u i) (v i) a trial ∧
        (s.p 64 / s.n) * Q i a ≤
          energy X (Journal.startRecords unit J unit_pos (u i)) b s.n (startLaw (u i) ha).p -
          avg (startLaw (u i) ha) (fun x =>
            energy X (Journal.startRecords unit J unit_pos (u i)) b s.n
              (kernel (startLaw (u i) ha) trial x))) :
    avg H.μ (fun a => ∑ i, Q i a) ≤
      s.p 1 * s.p 31999936 * (s.p 32000000 + s.p 31360000 * Journal.erasureMass H erase) := by
  have hr := div_pos (s.positive 64) F.n_pos
  have hp (i : ι) (a : Ω) (ha : 0 < H.μ.p a) (hq : 0 < Q i a) :
      s.p 64 / s.n * Q i a ≤ Journal.nodeDrop unit J b s.n (u i) (v i) a := by
    obtain ⟨Y, trial, ht, hgain⟩ := profit i a ha hq
    rw [Journal.nodeDrop_eq unit J unit_pos b s.n (u i) (v i) (hv.order i) ha trial ht]
    exact hgain
  have h := Journal.pay_at_rate unit J unit_pos hb F.n_pos hr u v hv.order Q hp
  apply le_of_mul_le_mul_left _ hr
  refine (h.trans (combined_le J erase F hj u v hv hb)).trans_eq ?_
  rw [mul_left_comm _ (s.p 1 * s.p 31999936), ← mul_assoc,
    mul_assoc (s.p 1) (s.p 31999936), reciprocal, mul_one]

end
end SFM.InformationCost
