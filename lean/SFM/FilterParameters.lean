module

public import SFM.FilterSample
public import SFM.InformationCost

/-!
# The slab sample and loss allowance on the exponent grid

The sample is a list of at most ceil(n/k^5) exact minimum tests. A
failed virtual comparison at the end of this list has probability at most
exp(−log²(2n)). On a surviving branch no more than ceil(k^5 log²(2n))
slabs can improve the incumbent, now or after any later improvement.
-/

@[expose] public section
namespace SFM.FilterTail
open Finset Movement Resample FiniteMenu RestrictionAudit Kernels Transfer Budget InformationCost
open scoped Classical
noncomputable section

variable (s : Scale)

def slabSize : ℕ := ⌈s.p 32000⌉₊
def samples : ℕ := ⌈s.p 31840000⌉₊
def logTail := (Real.log (2 * s.n)) ^ 2
def tailCap : ℕ := ⌈s.p 160000 * logTail s⌉₊
def probeAllowance : ℝ := (s.p 64 / s.n) * probeCost (slabSize s)
def edgeCap : ℝ := (11/10) * s.p (-31680000)

theorem scale_ge {a : ℤ} (ha : 0 ≤ a) : 1 ≤ s.p a :=
  s.pzero.symm.le.trans (s.mono ha)

theorem rounded {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans hx)]

theorem size_upper : (slabSize s : ℝ) ≤ 2 * s.p 32000 :=
  rounded (scale_ge s (by decide))

theorem probe_upper : (probeCost (slabSize s) : ℝ) ≤ 16 * s.p 96000 := by
  have hk := scale_ge s (a := 32000) (by decide)
  have h := size_upper s
  have h₁ : (slabSize s : ℝ) + 1 ≤ 3 * s.p 32000 := by linarith
  have h₂ : (slabSize s : ℝ)^2 + 1 ≤ 5 * s.p 32000 ^ 2 := by
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) h 2]
  have he : s.p 32000 ^ 3 = s.p 96000 := by rw [pow_succ, sq, s.mul, s.mul]; rfl
  rw [← he, probeCost]
  push_cast
  nlinarith only [mul_le_mul h₁ h₂ (by positivity) (by linarith), one_le_pow₀ (n := 3) hk]

theorem sample_cost : (probeCost (slabSize s) * samples s : ℕ) ≤ ⌊s.p 31936001⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_mul]
  have ht : (samples s : ℝ) ≤ 2 * s.p 31840000 := rounded (scale_ge s (by decide))
  refine (mul_le_mul (probe_upper s) ht (Nat.cast_nonneg _) (by have := s.nn 96000; positivity)).trans ?_
  rw [mul_mul_mul_comm, s.mul, show (16 : ℝ) * 2 = 32 by norm_num]
  exact s.step_le (by decide)

theorem sample_product {M : ℕ} (hM : (M : ℝ) ≤ s.n) :
    (M : ℝ) * logTail s ≤ samples s * (tailCap s : ℝ) := by
  have hr : 0 ≤ logTail s := sq_nonneg _
  refine (mul_le_mul_of_nonneg_right hM hr).trans ?_
  apply le_trans _ (mul_le_mul (Nat.le_ceil (s.p 31840000))
    (Nat.le_ceil (s.p 160000 * logTail s)) (mul_nonneg (s.nn _) hr) (Nat.cast_nonneg _))
  rw [← mul_assoc, s.mul, show (31840000:ℤ) + 160000 = 32000000 by decide, s.unit]

theorem tail_upper :
    (tailCap s : ℝ) ≤ s.p 160000 * (logTail s + 1) := by
  unfold tailCap
  have hn : 0 ≤ logTail s := sq_nonneg _
  have h := Nat.ceil_lt_add_one (mul_nonneg (s.nn 160000) hn)
  rw [mul_add, mul_one]
  exact h.le.trans (add_le_add le_rfl (scale_ge s (by decide)))

theorem allowance_nonneg : 0 ≤ probeAllowance s :=
  mul_nonneg (div_nonneg (s.nn _) (zero_le_one.trans s.one_le)) (Nat.cast_nonneg _)

theorem allowance_upper {M : ℕ} (hM : (M : ℝ) ≤ s.n) :
    (M : ℝ) * probeAllowance s ≤ 16 * s.p 160000 := by
  have hn : 0 < s.n := zero_lt_one.trans_le s.one_le
  apply (mul_le_mul_of_nonneg_right hM (allowance_nonneg s)).trans
  rw [probeAllowance, ← mul_assoc, mul_div_cancel₀ _ hn.ne']
  refine (mul_le_mul_of_nonneg_left (probe_upper s) (s.nn 64)).trans ?_
  rw [mul_left_comm, s.mul]
  exact mul_le_mul_of_nonneg_left (s.mono (by decide)) (by norm_num)

theorem initial_rate :
    (slabSize s : ℝ) * (8 * edgeCap s) ≤ 18 * s.p (-31648000) := by
  have hp := s.positive (-31680000)
  unfold edgeCap
  refine (mul_le_mul_of_nonneg_right (size_upper s) (by positivity)).trans ?_
  rw [← show s.p 32000 * s.p (-31680000) = s.p (-31648000) by rw [s.mul]; rfl]
  linarith only [mul_nonneg (s.nn 32000) hp.le]

variable {L : Type*} [Fintype L] {n C N : ℕ} {s}

theorem log_slack (F : Bounds s L n C N) :
    36 * (logTail s + 17) ≤ s.p 1 := by
  have hp := F.n_pos
  have hn : 2 ≤ s.n := by rw [F.actual]; exact_mod_cast F.positive
  have hw : 8 ≤ logs n C := by linarith [logs_base (C := C) F.positive, log_lower F.positive]
  have hlo : Real.log (2 * s.n) ≤ logs n C := by
    rw [Real.log_mul (by norm_num) hp.ne']
    have h2 := Real.log_le_log (by norm_num) hn
    rw [F.actual] at h2 ⊢
    linarith [logs_base (C := C) F.positive, log_lower F.positive]
  have hx : 0 ≤ Real.log (2 * s.n) := Real.log_nonneg (by linarith)
  have ht : logTail s ≤ logs n C ^ 2 := pow_le_pow_left₀ hx hlo _
  apply le_trans _ F.large
  nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg (logs n C))]

/-- The factor two pays for subsequent conditional identifications and
registered-edge exclusions after their feedback has been absorbed. -/
theorem filter_budget (F : Bounds s L n C N) {M : ℕ} (hM : (M : ℝ) ≤ s.n) :
    2 * ((slabSize s : ℝ) * (8 * edgeCap s) *
      ((tailCap s : ℝ) + (M : ℝ) * probeAllowance s)) ≤ s.p 1 * s.p (-31488000) := by
  have hh : (tailCap s : ℝ) + (M : ℝ) * probeAllowance s ≤
      s.p 160000 * (logTail s + 17) := by
    linarith only [tail_upper s, allowance_upper s hM]
  have hn := allowance_nonneg s
  have hd := s.nn (-31648000)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (initial_rate s) hh (by positivity) (by positivity)) (by norm_num)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (log_slack F) (s.nn (-31488000)))
  rw [← show s.p (-31648000) * s.p 160000 = s.p (-31488000) by rw [s.mul]; rfl]
  ring

variable {α ι Ω : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype Ω]
  {F : Finset (Form (Finset α))}

/-- The query bound and the virtual failure estimate concern the same
tree, without any independence hypothesis on later observations. -/
theorem birth_sample (hf : Local.family α (Fin (slabSize s)) ⊆ F)
    (ρ : ι → Labels α (Fin (slabSize s))) (μ : Law Ω) (f : Ω → Finset α → ℝ)
    (hsub : ∀ a, IsSubmodular (f a)) (U : Finset α)
    (hM : (Fintype.card ι : ℝ) ≤ s.n) :
    ∃ d : ℕ, (d : ℝ) ≤ s.p 31936001 ∧ ∃ p : Local.Tree F (Finset α) d,
      ∀ h : List (Finset α), U ∈ h →
        let z := fun a => SignOracle.finish (observe F) (f a) h p
        (∀ a, (z a).2 ∈ (z a).1 ∧ f a (z a).2 ≤ f a U) ∧
        prob μ.p (fun a => tailCap s < (below (values ρ (f a)) (f a (z a).2)).card) ≤
          Real.exp (-logTail s) := by
  obtain ⟨d, hd, p, hp⟩ := sampled hf ρ μ f hsub U (sample_product s hM)
  rw [Fintype.card_fin] at hd
  exact ⟨d, (Nat.cast_le.mpr (hd.trans (sample_cost s))).trans (Nat.floor_le (s.nn _)), p, hp⟩

end
end SFM.FilterTail
