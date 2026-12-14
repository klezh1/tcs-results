module
public import SFM.TickProcess
public import SFM.RecordEntropy

/-!
# Information on disjoint intervals of an adaptive transcript

A stop records the full transcript at its endpoint. We use the change
of the log probability of the true latent record. Conditioning at the
later end gives the posterior-to-prior relative entropy. Conditioning
at either end gives minus the entropy at that end. Working on the
finite space of tables and random tapes avoids any regularity assumption
on a law on real-valued functions.
-/

@[expose] public section
namespace SFM.Information
open Finset Real Resample Movement Ticks
open scoped Classical
noncomputable section

variable {Ω T Y T' : Type*} [Fintype Ω] (μ : Law Ω)

theorem push_sum [Fintype Y] (r : Ω → Y) (p : Ω → ℝ) (g : Y → ℝ) :
    ∑ b, p b * g (r b) = ∑ y, lawOf r p y * g y := by
  simp only [lawOf, prob, sum_mul]
  rw [sum_comm (s := (univ : Finset Y))]
  apply sum_congr rfl
  intro b _
  simp [flag]

theorem fiber_eq (t : Ω → T) {a b : Ω} (h : t a = t b) :
    kernel μ t a = kernel μ t b := by
  funext c
  simp only [kernel, mass, h]

theorem condition (t : Ω → T) (g : Ω → Ω → ℝ)
    (hg : ∀ a b, t a = t b → g a = g b) :
    avg μ (fun a => g a a) = avg μ (fun a => ∑ b, kernel μ t a b * g a b) := by
  unfold avg
  rw [← mean_posterior μ t (fun a => g a a)]
  apply sum_congr rfl
  intro a _
  congr 1
  apply sum_congr rfl
  intro b _
  by_cases h : t b = t a
  · exact congrArg (fun F : Ω → ℝ => kernel μ t a b * F b) (hg b a h)
  · simp [kernel, h]

def score (t : Ω → T) (r : Ω → Y) (a : Ω) :=
  log (lawOf r (kernel μ t a) (r a))

theorem mean_score [Fintype Y] (t : Ω → T) (r : Ω → Y) :
    avg μ (score μ t r) = - avg μ (fun a => entropy r (kernel μ t a)) := by
  rw [show score μ t r = fun a => log (lawOf r (kernel μ t a) (r a)) from rfl,
    condition μ t (fun a b => log (lawOf r (kernel μ t a) (r b)))
      (fun a b h => by rw [fiber_eq μ t h])]
  simp only [entropy, avg, mul_neg, sum_neg_distrib, neg_neg]
  exact sum_congr rfl fun a _ => congrArg (μ.p a * ·)
    (push_sum r (kernel μ t a) (fun y => log (lawOf r (kernel μ t a) y)))

abbrev gain [Fintype Y] (r : Ω → Y) (p q : Ω → ℝ) := RecordEntropy.charge r p q

theorem score_gain [Fintype Y] (t : Ω → T) (u : Ω → T') (r : Ω → Y)
    (href : ∀ a b, u a = u b → t a = t b)
    (A : Ω → ℝ) (ha : ∀ a b, u a = u b → A a = A b) :
    avg μ (fun a => A a * (score μ u r a - score μ t r a)) =
      avg μ (fun a => A a * gain r (kernel μ t a) (kernel μ u a)) := by
  let g : Ω → Y → ℝ := fun a y =>
    log (lawOf r (kernel μ u a) y) - log (lawOf r (kernel μ t a) y)
  have he : (fun a => A a * (score μ u r a - score μ t r a)) =
      fun a => A a * g a (r a) := rfl
  rw [he, condition μ u (fun a b => A a * g a (r b))
    (fun a b h => by unfold g; rw [ha a b h, fiber_eq μ u h, fiber_eq μ t (href a b h)])]
  unfold avg
  apply sum_congr rfl
  intro a _
  rcases (μ.nonneg a).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  simp_rw [mul_left_comm (kernel μ u a _) (A a), ← mul_sum, push_sum r _ (g a)]
  simp only [g, gain, RecordEntropy.charge, divergence, mul_sub, sum_sub_distrib, sum_add_distrib, law_total,
    kernel_total μ t h, kernel_total μ u h, sub_add_cancel]

theorem mean_gain [Fintype Y] (t : Ω → T) (u : Ω → T') (r : Ω → Y)
    (href : ∀ a b, u a = u b → t a = t b) :
    avg μ (fun a => gain r (kernel μ t a) (kernel μ u a)) =
    avg μ (fun a => entropy r (kernel μ t a)) -
      avg μ (fun a => entropy r (kernel μ u a)) := by
  have h := score_gain μ t u r href (fun _ => 1) (by simp)
  simp only [one_mul, avg_sub, mean_score] at h
  linarith only [h]

variable (H : History Ω T)

/-- An endpoint can be recognized when it has been reached. -/
structure Stop (H : History Ω T) where
  time : Ω → ℕ
  known : ∀ t a b, H.info t a = H.info t b → time a ≤ t → time a = time b

namespace Stop

variable {H} (u v : Stop H)

def view (a : Ω) := (u.time a, H.info (u.time a) a)

theorem view_sound {a b : Ω} (he : u.view b = u.view a) :
    H.info (u.time a) b = H.info (u.time a) a := by
  obtain ⟨h, h'⟩ := Prod.mk.inj he
  rwa [h] at h'

theorem refine (huv : ∀ a, u.time a ≤ v.time a) (a b : Ω)
    (he : v.view a = v.view b) : u.view a = u.view b := by
  have hi := v.view_sound he.symm
  have hk := u.known _ _ _ hi.symm (huv a)
  unfold view
  rw [← hk, H.earlier (huv a) hi]

theorem row (a : Ω) :
    kernel H.μ u.view a = kernel H.μ (H.info (u.time a)) a := by
  have h (b : Ω) : u.view b = u.view a ↔ H.info (u.time a) b = H.info (u.time a) a := by
    refine ⟨fun h => u.view_sound h, fun h => ?_⟩
    have hk := u.known _ _ _ h.symm (le_refl _)
    unfold view
    rw [← hk, h]
  funext b
  simp only [kernel, mass, h]

def active (t : ℕ) (a : Ω) := u.time a ≤ t ∧ t < v.time a

theorem active_eq (t : ℕ) {a b : Ω} (he : H.info t a = H.info t b) :
    u.active v t a ↔ u.active v t b := by
  constructor
  · intro ha
    refine ⟨by rw [← u.known _ a b he ha.1]; exact ha.1, lt_of_not_ge ?_⟩
    intro h
    rw [v.known _ b a he.symm h] at h
    exact ha.2.not_ge h
  · intro hb
    refine ⟨by rw [← u.known _ b a he.symm hb.1]; exact hb.1, lt_of_not_ge ?_⟩
    intro h
    rw [v.known _ a b he h] at h
    exact hb.2.not_ge h

theorem difference (N : ℕ) (a : Ω) (f : ℕ → ℝ)
    (huv : u.time a ≤ v.time a) (hv : v.time a ≤ N) :
    f (v.time a) - f (u.time a) =
      ∑ t ∈ range N, flag (u.active v t) a * (f (t+1) - f t) := by
  have h : (range N).filter (fun t => u.active v t a) = Ico (u.time a) (v.time a) := by
    ext t
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    unfold active
    exact ⟨And.right, fun hl => ⟨hl.2.trans_le hv, hl⟩⟩
  simp only [flag, ite_mul, one_mul, zero_mul, ← sum_filter, h]
  rw [sum_Ico_eq_sub _ huv, sum_range_sub, sum_range_sub]
  ring

/-- Relative entropy over the stopped interval equals in expectation the
sum of the one-step charges of the same frozen record on active edges. -/
theorem split [Fintype Y] (N : ℕ) (r : Ω → Y) (huv : ∀ a, u.time a ≤ v.time a)
    (hv : ∀ a, v.time a ≤ N) :
    avg H.μ (fun a => gain r (kernel H.μ u.view a) (kernel H.μ v.view a)) =
      ∑ t ∈ range N, avg H.μ (fun a => flag (u.active v t) a *
        gain r (kernel H.μ (H.info t) a) (kernel H.μ (H.info (t+1)) a)) := by
  have h := score_gain H.μ u.view v.view r (u.refine v huv) (fun _ => 1) (by simp)
  simp only [one_mul] at h
  rw [← h]
  have hs (a : Ω) :
      score H.μ v.view r a - score H.μ u.view r a =
      ∑ t ∈ range N, flag (u.active v t) a *
        (score H.μ (H.info (t+1)) r a - score H.μ (H.info t) r a) := by
    simp only [score, v.row, u.row]
    exact u.difference v N a (fun t => score H.μ (H.info t) r a) (huv a) (hv a)
  simp only [hs]
  rw [show ∀ F : ℕ → Ω → ℝ,
        avg H.μ (fun a => ∑ t ∈ range N, F t a) = ∑ t ∈ range N, avg H.μ (F t) from by
          intro F; simp only [avg, mul_sum]; rw [sum_comm]]
  refine sum_congr rfl fun t _ => score_gain H.μ _ _ r (H.refines t) _ ?_
  intro a b he
  simp only [flag, u.active_eq v t (H.refines t a b he)]

end Stop

end
end SFM.Information
