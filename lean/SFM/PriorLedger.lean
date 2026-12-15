module

public import SFM.PriorExit

/-!
# Paying for the last batch of a finite-prior rule

Complete the current batch in the analytical law. A successful leaf
with a posted charge below the cutoff survives compilation to the
hard query cap. No bound on a clipped version of an experiment is used.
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
open Budget Certificate
variable [Fintype R]

theorem markov (s : Scale) (a : Accounts s) (bill : Point ι R B T → ℝ)
    (nn : ∀ w, 0 < (F.distribution P π z T).p w → 0 ≤ bill w)
    (charge : Movement.avg (F.distribution P π z T) bill ≤ a.total) :
    s.p 63999968 * prob (F.distribution P π z T).p (fun w => s.p 63999968 ≤ bill w)
      ≤ a.total := by
  change s.p 63999968 * Movement.avg (F.distribution P π z T)
    (Movement.flag (fun w => s.p 63999968 ≤ bill w)) ≤ _
  rw [← avg_scale]
  refine le_trans (avg_mono _ ?_) charge
  intro w hw
  unfold Movement.flag
  split
  · rwa [mul_one]
  · simpa using nn w hw

/-- The plan returned in the conclusion has a common per-path call
bound even on inputs outside the support of the prior. -/
theorem plan (s : Scale) (a : Accounts s) (bill : Point ι R B T → ℝ)
    (nn : ∀ w, 0 < (F.distribution P π z T).p w → 0 ≤ bill w)
    (charge : Movement.avg (F.distribution P π z T) bill ≤ a.total)
    (guards : prob (F.distribution P π z T).p (F.rejected P π z) ≤ 1 / 20 + s.p (-32))
    (close : ∀ w, 0 < (F.distribution P π z T).p w → ¬ F.rejected P π z w →
      bill w < s.p 63999968 →
        ((F.snapshot P π z T w).paid.length : ℝ) ≤ bill w ∧
        F.reliable P π (s.p (-31360000)) (F.snapshot P π z T w)) :
    ∃ (m : ℕ) (μ : Law (Policy Q R Y S [] (depth s) T) (Fin m)),
      4 / 5 ≤ μ.mean (fun p => π.mean (fun y => chance P P.prob y p)) := by
  refine (F.machine P π.sample).compile_law P π (State.initial π z) T (depth s) ?_
  apply prior_success a (F.markov P π z s a bill nn charge) (le_refl (1 / 20))
  have hl := F.losses P π z (depth s) (s.nn (-31360000))
    (fun w => s.p 63999968 ≤ bill w) (by
      intro w hw hc h
      have h' : bill w < s.p 63999968 := lt_of_not_ge h
      obtain ⟨hpaid,hrel⟩ := close w hw hc h'
      exact ⟨Nat.cast_le.mp (hpaid.trans (h'.le.trans (depth_ge s))),hrel⟩)
  apply le_trans hl
  rw [add_assoc _ (1 / 20)]
  gcongr

/-- The closing test can be checked as a local state invariant,
without reasoning about hidden samples in complete words. -/
theorem clean_close (s : Scale) (T : ℕ) (bill : State ι Q σ → ℝ)
    (I : ℕ → State ι Q σ → Prop)
    (initial : I 0 (State.initial π z))
    (advance : ∀ j, j < T → ∀ u, I j u → ∀ hu : u.positive, ∀ e,
      (F.decide u hu).action.keep e →
      ((F.decide u hu).advance P π.sample e).positive →
      I (j+1) ((F.decide u hu).advance P π.sample e))
    (last : ∀ u, I T u → u.positive → bill u < s.p 63999968 →
        (u.paid.length : ℝ) ≤ bill u ∧ F.reliable P π (s.p (-31360000)) u)
    (w : Point ι R B T) (hw : 0 < (F.distribution P π z T).p w)
    (hc : ¬ F.rejected P π z w) (he : bill (F.snapshot P π z T w) < s.p 63999968) :
    ((F.snapshot P π z T w).paid.length : ℝ) ≤ bill (F.snapshot P π z T w) ∧
        F.reliable P π (s.p (-31360000)) (F.snapshot P π z T w) := by
  refine last _ ?_ (F.read_positive P π z w (le_refl T) hw) he
  have h := F.invariant P π z I initial advance (List.ofFn w.2)
    (by simp) (F.terminal_positive P π z w hw) (not_not.mp hc)
  rw [List.length_ofFn] at h
  rw [final_state]
  exact h

end Rule
end
end SFM.Prior
