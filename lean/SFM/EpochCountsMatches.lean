module
public import SFM.EpochCountsBirth

/-!
# Both support matching bounds on one observation history

Each selected pair violates the original age test. The weighted bound
uses a different tolerance at each support radius, while the uniform
bound uses one fixed clock and both stopped scalar estimates.
-/

@[expose] public section
namespace SFM.EpochCounts

open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

variable {Ω T L E : Type*} [Fintype Ω] {H : History Ω T}
  {N n : ℕ} {s : Scale} {X : L → Ω → Bool} {r : ℝ}

/-- A single increasing matching at a prescribed positive support radius.
Birth and selection may use arbitrary bounded stopping times. -/
structure ListAt (s : Scale) (H : History Ω T) (X : L → Ω → Bool)
    (E : Type*) (N n : ℕ) (r : ℝ) where
  calendar : Calendar H L E N
  pairs : Ω → Finset (MatchedPair L)
  positive : 0 < r
  bounded : r ≤ 8
  matched : ∀ a, 0 < H.μ.p a → EpochMatching (pairs a)
  floor : ∀ a, 0 < H.μ.p a → ∀ p ∈ pairs a,
    1 / (n : ℝ)^3 ≤ (H.frame X p.birth a).d p.left p.right
  violation : ∀ a, 0 < H.μ.p a → ∀ p ∈ pairs a, calendar.Violation s X a p r

namespace ListAt
variable (M : ListAt s H X E N n r)

def size (a : Ω) := ((M.pairs a).card : ℝ)

theorem size_nonneg (a : Ω) : 0 ≤ M.size a := Nat.cast_nonneg _

theorem interval {a : Ω} (ha : 0 < H.μ.p a) {p : MatchedPair L} (hp : p ∈ M.pairs a) :
    p.birth ≤ p.chosen ∧ p.chosen ≤ N := by
  obtain ⟨e, he, _⟩ := M.violation a ha p hp
  rw [← he.1, ← he.2.1]
  exact ⟨M.calendar.order _ _ _, M.calendar.horizon _ _ _⟩

theorem moved {a : Ω} (ha : 0 < H.μ.p a) {p : MatchedPair L} (hp : p ∈ M.pairs a) :
    H.Moved X N (1 / (n : ℝ)^3) (s.p (-4) * r) a p := by
  obtain ⟨_, _, u, v, hu, hv, _, hm⟩ := M.violation a ha p hp
  obtain ⟨ho, hN⟩ := M.interval ha hp
  refine ⟨ho, hN, M.floor a ha p hp, ?_⟩
  have hd : 0 ≤ (H.frame X p.birth a).d p.left p.right :=
    (show 0 ≤ 1 / (n : ℝ)^3 by positivity).trans (M.floor a ha p hp)
  have hd' : (H.frame X p.birth a).d p.left p.right ≤ 1 := by
    rw [H.frame_d]
    exact prob_le_one (kernel_nonneg _ _ _) (kernel_total H.μ _ ha) _
  have hc := (metric_lower (t := (H.frame X p.birth a).b p.left p.right) s hu hv hd hd').2.1
  rw [mul_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left ((mul_nonneg hu hd).trans hc)) (s.nn _)) hm

variable [Fintype L]

/-- The radius cancels exactly with the support cap after multiplication
by r². The right side includes the fixed endpoints and every dyadic
clock. -/
theorem scaled (hn : 1 ≤ n) (hL : Fintype.card L = n + 2) (hs : s.n = (n : ℝ)) :
    r^2 * avg H.μ M.size ≤ matchingFactor n * s.p 32000008 := by
  have hh : s.p (-4) * r ≤ 1 := by
    have hc := s.small (show (-4:ℤ) < 0 by decide)
    linarith only [mul_le_mul_of_nonneg_left M.bounded (s.nn (-4)), hc]
  have h := H.matching_application X N M.pairs hn hL (mul_pos (s.positive _) M.positive)
    hh M.matched (fun _ ha _ hp => M.moved ha hp)
  rw [le_div_iff₀ (sq_pos_of_pos (mul_pos (s.positive _) M.positive)), mul_pow] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (s.positive (-4)))
  calc
    _ = avg H.μ M.size * (s.p (-4)^2 * r^2) := by ring
    _ ≤ (n : ℝ) * matchingFactor n := h
    _ = _ := by
      rw [← hs, mul_left_comm (s.p (-4)^2), sq, s.mul, s.mul]
      exact (mul_comm _ _).trans (congrArg (fun x => (matchingFactor n : ℝ) * x) s.unit.symm)

def fast (a : Ω) :=
  (M.pairs a).filter fun p => H.Moved X N (1 / (n : ℝ)^3) (s.p (-15872004)) a p

omit [Fintype L] in
private theorem subset_matching {S S' : Finset (MatchedPair L)}
    (h : EpochMatching S) (hsub : S' ⊆ S) : EpochMatching S' :=
  ⟨fun p hp q hq => h.epochs p (hsub hp) q (hsub hq),
   fun p hp q hq => h.matching p (hsub hp) q (hsub hq)⟩

omit [Fintype L] in
theorem fast_matched (a : Ω) (ha : 0 < H.μ.p a) : EpochMatching (M.fast a) :=
  subset_matching (M.matched a ha) (filter_subset _ _)

variable [Fintype E]

theorem path_bound (a : Ω) (ha : 0 < H.μ.p a) :
    M.size a ≤ ((M.fast a).card : ℝ) +
      2 * ∑ i, ∑ e, M.calendar.cost s X i e a := by
  let q := H.Moved X N (1 / (n : ℝ)^3) (s.p (-15872004)) a
  let S := (M.pairs a).filter fun p => ¬q p
  have hs : M.size a = ((M.fast a).card : ℝ) + S.card := by
    rw [size, ← Nat.cast_add, fast]
    exact congrArg Nat.cast (card_filter_add_card_filter_not (s := M.pairs a) q).symm
  rw [hs]
  apply add_le_add_right
  apply M.calendar.injection (subset_matching (M.matched a ha) (filter_subset _ _))
    (fun i e => M.calendar.cost s X i e a) (fun i e => M.calendar.cost_nn s X i e a)
  intro p hp
  obtain ⟨hp', hnot⟩ := mem_filter.mp hp
  refine (M.calendar.classify s X ha M.positive.le (M.violation a ha p hp')).resolve_left ?_
  intro he
  exact hnot ⟨(M.interval ha hp').1, (M.interval ha hp').2, M.floor a ha p hp', he⟩

theorem uniform (hn : 1 ≤ n) (hL : Fintype.card L = n + 2)
    (hs : s.n = (n : ℝ)) (hfactor : (matchingFactor n : ℝ) ≤ s.p 1) :
    avg H.μ M.size ≤ s.p 63745000 := by
  have hη : s.p (-15872004) ≤ 1 := (s.small (by decide)).trans (by norm_num)
  have hfast : avg H.μ (fun a => ((M.fast a).card : ℝ)) ≤ s.p 63744009 := by
    refine (H.matching_application X N M.fast hn hL (s.positive _) hη M.fast_matched
      (fun _ _ _ hp => (mem_filter.mp hp).2)).trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos (s.positive _)), sq, s.mul, s.mul, ← hs, ← s.unit]
    exact s.combine hfactor (by decide)
  have hl : (Fintype.card L : ℝ) ≤ s.p 32000001 := by
    rw [hL, Nat.cast_add, Nat.cast_ofNat, ← hs, ← s.unit]
    linarith only [s.step_le (show (32000000:ℤ) < 32000001 by decide), s.unit, s.one_le]
  have hl₂ : (Fintype.card L : ℝ)^2 ≤ s.p 64000002 := by
    have hq := pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2
    rwa [sq (s.p 32000001), s.mul] at hq
  have hsq : s.p 1920013 *
      avg H.μ (fun a => ∑ i, ∑ e, M.calendar.squareCost X i e a) ≤ s.p 33920014 :=
    s.combine ((M.calendar.total_squares X).trans hl) (by decide)
  have hr : s.p (-380000) *
      avg H.μ (fun a => ∑ i, ∑ e, M.calendar.rowCost X (s.p (-960000)) i e a) ≤
      s.p 63620002 :=
    s.combine ((M.calendar.total_rows X (s.positive _)).trans hl₂) (by decide)
  have h := avg_mono H.μ M.path_bound
  simp only [Calendar.cost, sum_add_distrib, ← mul_sum, avg_add, avg_scale] at h
  apply h.trans
  linarith only [hfast, hsq, hr, s.nn 63744009,
    s.mono (show (33920014:ℤ) ≤ 63744009 by decide),
    s.mono (show (63620002:ℤ) ≤ 63744009 by decide),
    s.step_le (show (63744009:ℤ) < 63745000 by decide)]

end ListAt
end
end SFM.EpochCounts
