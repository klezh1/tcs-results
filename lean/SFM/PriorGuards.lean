module

public import SFM.PriorLedger

/-!
# First failures and predictable checks

A permanent restriction uses one unit of dimension even if its virtual
check fails. The total expected error therefore uses the initial
dimension instead of the (potentially much larger) clock horizon.
-/

@[expose] public section
namespace SFM.Prior
open Finset Kernels Movement
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] {T t : ℕ}
    (P : Problem Ω Code Q A R Y S) (π : Law Ω ι) (F : Rule ι Q R Y B σ S) (z : σ)

namespace Rule
open Budget

def clean (l : List (Letter R B)) : Prop :=
  (F.machine P π.sample).passes (State.initial π z) [] l

/-- Identify a first faulty row using no information from after this
virtual observation. -/
theorem first_fault (l : List (Letter R B)) (i : ι)
    (hi : 0 < (F.read P π z l).weight i)
    (hf : ¬ F.clean P π z l) :
    ∃ k < l.length, F.clean P π z (l.take k) ∧
      (F.step (F.read P π z (l.take k))).action.fault i := by
  induction l using List.reverseRecOn with
  | nil => exact False.elim (hf trivial)
  | append_singleton l e ih =>
    rw [read_snoc] at hi
    let u := F.read P π z l
    have hn : 0 ≤ u.weight i := by
      rw [show u = F.read P π z l from rfl, read_weight]
      exact Machine.weights_nonneg _ _ _ _ _ _
    change 0 < u.weight i * (F.step u).action.prob P π.sample i e at hi
    have hw := hn.lt_of_ne (fun he => by rw [← he, zero_mul] at hi; exact lt_irrefl _ hi)
    by_cases hc : F.clean P π z l
    · have he := (F.step u).action.nonneg P π.sample i e
      have hp := he.lt_of_ne (fun hh => by rw [← hh, mul_zero] at hi; exact lt_irrefl _ hi)
      refine ⟨l.length, by simp, ?_⟩
      rw [List.take_left]
      exact ⟨hc,Action.fault_of_false P π.sample _ i e hp
        (fun h => hf ((F.passes_snoc P π z l e).mpr ⟨hc,h⟩))⟩
    · obtain ⟨k,hk,h⟩ := ih hw hc
      refine ⟨k, by simp; omega, ?_⟩
      rwa [List.take_append_of_le_length hk.le]

variable [Fintype R]

/-- The statistic may use the *whole* public prefix, including the
finite independent choices that have already been disclosed. -/
theorem prefix_mean (ht : t ≤ T) (f : List (Letter R B) → ι → ℝ)
    (a : Point ι R B T) (ha : 0 < (F.distribution P π z T).p a) :
    let τ := (F.transcript P π z T).info t
    Resample.posterior (F.distribution P π z T) τ (fun w => f (τ w) w.1) a =
      Movement.avg ((F.snapshot P π z t a).rows (F.read_positive P π z a ht ha)) (f (τ a)) := by
  let τ := (F.transcript P π z T).info t
  refine Eq.trans ?_ (F.read_posterior P π z a ht ha (f (τ a)))
  unfold Resample.posterior
  refine sum_congr rfl fun w _ => ?_
  change Resample.kernel _ τ a w * f (τ w) w.1 = Resample.kernel _ τ a w * _
  by_cases he : τ w = τ a
  · rw [he]
  · simp only [Resample.kernel, ite_eq_right he, zero_mul]

variable (select : State ι Q σ → Prop)

def attempt (l : List (Letter R B)) : Prop :=
  F.clean P π z l ∧ select (F.read P π z l)

def lossesAt (t : ℕ) (w : Point ι R B T) :=
  F.attempt P π z select ((List.ofFn w.2).take t) ∧ F.failed P π z t w

theorem step_bound (ht : t < T) {δ : ℝ}
    (hr : ∀ l : List (Letter R B), l.length < T → F.attempt P π z select l →
      ∀ hu : (F.read P π z l).positive,
        prob ((F.read P π z l).rows hu).p ((F.step (F.read P π z l)).action.fault) ≤ δ) :
    prob (F.distribution P π z T).p (F.lossesAt P π z select t) ≤
      δ * prob (F.distribution P π z T).p
        (fun w => F.attempt P π z select ((List.ofFn w.2).take t)) := by
  let μ := F.distribution P π z T
  let τ := (F.transcript P π z T).info t
  let f (l : List (Letter R B)) := flag (fun i => F.attempt P π z select l ∧
    (F.step (F.read P π z l)).action.fault i)
  change Movement.avg μ (fun w => f (τ w) w.1) ≤
    δ * Movement.avg μ (flag (fun w => F.attempt P π z select (τ w)))
  rw [← avg_scale]
  unfold Movement.avg
  rw [← Resample.mean_posterior μ τ (fun w => f (τ w) w.1)]
  refine avg_mono μ ?_
  intro a ha
  rw [F.prefix_mean P π z ht.le f a ha]
  have hu : (F.read P π z (τ a)).positive := F.read_positive P π z a ht.le ha
  change Movement.avg ((F.read P π z (τ a)).rows hu) (f (τ a)) ≤
    δ * flag (fun w => F.attempt P π z select (τ w)) a
  by_cases he : F.attempt P π z select (τ a)
  · have hl : (τ a).length < T := by
      change ((List.ofFn a.2).take t).length < T
      simp [min_eq_left ht.le, ht]
    simpa [f, Movement.avg, flag, prob, he] using hr (τ a) hl he hu
  · simp [f, Movement.avg, flag, he]

end Rule
end
end SFM.Prior
