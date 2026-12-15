module

public import SFM.PriorInvariant

/-!
# Charging virtual failures to the current posterior

One failure can end the analysis. The union bound charges the risk on
the history that selects a check. It does not condition the calibration
or the test leading to that history on its own future success.
-/

@[expose] public section
namespace SFM.Prior
open Finset Kernels Movement
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ : Type} {S : List Q → Type}
  [Fintype B] [Fintype ι] {T t : ℕ}
  (P : Problem Ω Code Q A R Y S) (π : Law Ω ι) (F : Rule ι Q R Y B σ S) (z : σ)

/-- A check is faulty in the hidden row precisely when it would return
false. A genuine query, a draw, and a signal never cause this event. -/
def Action.fault {h : List Q} : Action ι Q B S h → ι → Prop
  | .check ok, i => ok i = false
  | _, _ => False

omit [Fintype ι] in
theorem Action.fault_of_false {h : List Q} (x : ι → Ω) (a : Action ι Q B S h)
    (i : ι) (e : Letter R B) (hp : 0 < a.prob P x i e) (hk : ¬a.keep e) :
    a.fault i := by
  cases a with
  | check ok =>
    rcases e with r | b | u
    · simp [keep] at hk
    · cases b
      · by_contra hn
        simp [fault] at hn
        simp [prob, hn] at hp
      · simp [keep] at hk
    · simp [keep] at hk
  | _ => simp [keep] at hk

namespace Rule

/-- Every rejected word of positive mass contains a failed test on the
same prior row. -/
theorem failed_check (l : List (Letter R B)) (i : ι)
    (hi : 0 < (F.read P π z l).weight i)
    (hf : ¬ (F.machine P π.sample).passes (State.initial π z) [] l) :
    ∃ k < l.length, (F.step (F.read P π z (l.take k))).action.fault i := by
  induction l using List.reverseRecOn with
  | nil => exact False.elim (hf trivial)
  | append_singleton l e ih =>
    rw [read_snoc] at hi
    let s := F.read P π z l
    have hn : 0 ≤ s.weight i := by
      rw [show s = F.read P π z l from rfl, read_weight]
      exact Machine.weights_nonneg _ _ _ _ _ _
    change 0 < s.weight i * (F.step s).action.prob P π.sample i e at hi
    have hw := hn.lt_of_ne (fun he => by rw [← he, zero_mul] at hi; exact lt_irrefl _ hi)
    rw [passes_snoc] at hf
    by_cases hc : (F.machine P π.sample).passes (State.initial π z) [] l
    · have he := (F.step s).action.nonneg P π.sample i e
      have hp := he.lt_of_ne (fun hh => by rw [← hh, mul_zero] at hi; exact lt_irrefl _ hi)
      refine ⟨l.length, by simp, ?_⟩
      rw [List.take_left]
      exact Action.fault_of_false P π.sample _ i e hp (fun h => hf ⟨hc,h⟩)
    · obtain ⟨k,hk,h⟩ := ih hw hc
      refine ⟨k, by simp; omega, ?_⟩
      rwa [List.take_append_of_le_length hk.le]

variable [Fintype R]

abbrev distribution (T : ℕ) :=
  (F.machine P π.sample).law P π (State.initial π z) T

abbrev transcript (T : ℕ) :=
  (F.machine P π.sample).history P π (State.initial π z) T

def snapshot (t : ℕ) (w : Point ι R B T) :=
  F.read P π z ((List.ofFn w.2).take t)

def rejected (w : Point ι R B T) :=
  ¬ (F.machine P π.sample).passes (State.initial π z) [] (List.ofFn w.2)

def failed (t : ℕ) (w : Point ι R B T) :=
  (F.step (F.snapshot P π z t w)).action.fault w.1

/-- Average a statistic depending on the reached state and the hidden
index over the posterior rows kept by the machine. -/
theorem local_mean (ht : t ≤ T)
    (f : State ι Q σ → ι → ℝ) (a : Point ι R B T)
    (ha : 0 < (F.distribution P π z T).p a) :
    Resample.posterior (F.distribution P π z T) ((F.transcript P π z T).info t)
      (fun w => f (F.snapshot P π z t w) w.1) a =
      avg ((F.snapshot P π z t a).rows (F.read_positive P π z a ht ha))
        (f (F.snapshot P π z t a)) := by
  refine Eq.trans ?_ (F.read_posterior P π z a ht ha (f (F.snapshot P π z t a)))
  unfold Resample.posterior
  refine sum_congr rfl fun w _ => ?_
  by_cases he : (F.transcript P π z T).info t w = (F.transcript P π z T).info t a
  · have h : F.snapshot P π z t w = F.snapshot P π z t a :=
      congrArg (F.read P π z) he
    exact congrArg (fun u => Resample.kernel (F.distribution P π z T)
      ((F.transcript P π z T).info t) a w * f u w.1) h
  · change Resample.kernel _ ((F.transcript P π z T).info t) a w * _ =
      Resample.kernel _ ((F.transcript P π z T).info t) a w * _
    simp only [Resample.kernel, ite_eq_right he, zero_mul]

theorem average_risk (ht : t ≤ T) (f : State ι Q σ → ι → ℝ)
    (r : Point ι R B T → ℝ)
    (hb : ∀ a, ∀ ha : 0 < (F.distribution P π z T).p a,
      avg ((F.snapshot P π z t a).rows (F.read_positive P π z a ht ha))
        (f (F.snapshot P π z t a)) ≤ r a) :
    avg (F.distribution P π z T) (fun w => f (F.snapshot P π z t w) w.1) ≤
      avg (F.distribution P π z T) r := by
  unfold Movement.avg
  rw [← Resample.mean_posterior _ ((F.transcript P π z T).info t)]
  exact avg_mono _ fun a ha => (F.local_mean P π z ht f a ha).le.trans (hb a ha)

theorem union_bound (T : ℕ) :
    prob (F.distribution P π z T).p (F.rejected P π z) ≤
      ∑ t ∈ range T, prob (F.distribution P π z T).p (F.failed P π z t) := by
  let μ := F.distribution P π z T
  unfold prob
  rw [sum_comm (s := range T)]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_sum]
  rcases (μ.nonneg w).eq_or_lt with hw | hw
  · change μ.p w * _ ≤ μ.p w * _
    rw [← hw, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ hw.le
  have hn (k : ℕ) (_ : k ∈ range T) : 0 ≤ flag (F.failed P π z k) w := by
    unfold flag
    split <;> simp
  by_cases e : F.rejected P π z w
  · obtain ⟨k,hk,hf⟩ := F.failed_check P π z _ w.1
      (by rw [F.full_weight P π z w]; exact hw) e
    rw [List.length_ofFn] at hk
    have hh : F.failed P π z k w := hf
    exact (show flag (F.rejected P π z) w ≤ flag (F.failed P π z k) w by
      simp [flag, e, hh]).trans (single_le_sum hn (mem_range.mpr hk))
  · simpa only [flag, ite_eq_right e] using sum_nonneg hn

end Rule
end
end SFM.Prior
