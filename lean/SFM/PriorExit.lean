module

public import SFM.PriorRisk
public import SFM.Certificate

/-!
# Precision of a return at the random stopping time

A public terminal state can certify its answer for the rows satisfying
the currently retained predicate. The predicate is not disclosed.
Averaging over final prefixes charges a single exclusion probability,
irrespective of the number of possible return times.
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

def invalid (u : State ι Q σ) (i : ι) :=
  ¬ P.valid (P.tag (π.sample i)) (F.result u)

def reliable (r : ℝ) (u : State ι Q σ) :=
  ∀ hu : u.positive, prob (u.rows hu).p (F.invalid P π u) ≤ r

/-- It suffices to solve every retained positive row for a single
predicate chosen at this public state. -/
theorem reliable_of_retained (u : State ι Q σ) (G : ι → Prop) {r : ℝ}
    (h : ∀ hu : u.positive, prob (u.rows hu).p (fun i => ¬ G i) ≤ r)
    (ok : ∀ i, 0 < u.weight i → G i → P.valid (P.tag (π.sample i)) (F.result u)) :
    F.reliable P π r u := by
  intro hu
  apply le_trans _ (h hu)
  refine avg_mono (u.rows hu) (f := flag (F.invalid P π u))
    (g := flag (fun i => ¬ G i)) ?_
  intro i hi
  by_cases hg : G i
  · simp [flag, invalid, ok i ((u.support hu i).mp hi) hg, hg]
  · simp [flag, hg]
    split <;> norm_num

theorem reliable_of_exact (u : State ι Q σ) {r : ℝ} (hr : 0 ≤ r)
    (ok : ∀ i, 0 < u.weight i → P.valid (P.tag (π.sample i)) (F.result u)) :
    F.reliable P π r u := by
  exact F.reliable_of_retained P π u (fun _ => True)
    (fun _ => by simpa [prob, flag] using hr) (fun i hi _ => ok i hi)

def mistake (r : ℝ) (w : Point ι R B T) :=
  F.reliable P π r (F.snapshot P π z T w) ∧ F.invalid P π (F.snapshot P π z T w) w.1

variable [Fintype R]

theorem mistake_le (T : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    prob (F.distribution P π z T).p (F.mistake P π z r) ≤ r := by
  let f (u : State ι Q σ) := flag (fun i => F.reliable P π r u ∧ F.invalid P π u i)
  have h := F.average_risk P π z (le_refl T) f (fun _ => r)
  rw [avg_const] at h
  apply h
  intro a ha
  let u := F.snapshot P π z T a
  have hu : u.positive := F.read_positive P π z a (le_refl T) ha
  change Movement.avg (u.rows hu) (f u) ≤ r
  by_cases ok : F.reliable P π r u
  · simpa [Movement.avg, f, flag, ok, prob] using ok hu
  · simpa [Movement.avg, f, flag, ok] using hr

omit [Fintype R] in
theorem final_state (w : Point ι R B T) :
    F.snapshot P π z T w = F.read P π z (List.ofFn w.2) := by
  unfold snapshot
  rw [List.take_of_length_le (by simp)]

def success (T d : ℕ) :=
  (F.machine P π.sample).succeeds P π (State.initial π z) T d

omit [Fintype R] in
theorem success_iff (d : ℕ) (w : Point ι R B T) :
    F.success P π z T d w ↔ ¬ F.rejected P π z w ∧
      (F.snapshot P π z T w).paid.length ≤ d ∧ ¬ F.invalid P π (F.snapshot P π z T w) w.1 := by
  rw [final_state, paid_read]
  simp only [rejected, invalid, not_not]
  rfl

/-- Every economic clean leaf is reliable. Cost overruns and failed
checks may coexist and their probabilities are charged separately. -/
theorem losses (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (expensive : Point ι R B T → Prop)
    (terminal : ∀ w, 0 < (F.distribution P π z T).p w → ¬ F.rejected P π z w →
      ¬ expensive w → (F.snapshot P π z T w).paid.length ≤ d ∧
        F.reliable P π r (F.snapshot P π z T w)) :
    1 - prob (F.distribution P π z T).p (F.success P π z T d) ≤
      prob (F.distribution P π z T).p expensive +
      prob (F.distribution P π z T).p (F.rejected P π z) + r := by
  let μ := F.distribution P π z T
  have h : Movement.avg μ (fun w => 1 - flag (F.success P π z T d) w) ≤
      Movement.avg μ (fun w => flag expensive w + flag (F.rejected P π z) w +
        flag (F.mistake P π z r) w) := by
    apply avg_mono
    intro w hw
    have h : F.success P π z T d w ∨ expensive w ∨ F.rejected P π z w ∨ F.mistake P π z r w := by
      by_cases he : expensive w
      · exact Or.inr (Or.inl he)
      by_cases hf : F.rejected P π z w
      · exact Or.inr (Or.inr (Or.inl hf))
      obtain ⟨hc,hr'⟩ := terminal w hw hf he
      by_cases hm : F.invalid P π (F.snapshot P π z T w) w.1
      · exact Or.inr (Or.inr (Or.inr ⟨hr',hm⟩))
      exact Or.inl ((F.success_iff P π z d w).mpr ⟨hf,hc,hm⟩)
    unfold flag
    split_ifs <;> norm_num
    tauto
  rw [avg_sub, avg_const, avg_add, avg_add] at h
  exact h.trans (add_le_add_right (F.mistake_le P π z T hr) _)

end Rule
end
end SFM.Prior
