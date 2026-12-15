module

public import SFM.FiniteMenuPaddingScale
public import SFM.PriorBatchReturn

/-!
# Spending one grid step on padding

The batches, stopping decisions, and expected ledger are unchanged. The
physical compiler cuts off a policy at the budget of the smaller problem.
-/

@[expose] public section
namespace SFM
open Finset Prior Movement Budget Kernels
open scoped Classical
noncomputable section

namespace FiniteMenu.Padding
variable {s : Scale}

theorem prior_bound (a : Accounts s) {success exhausted other : ℝ}
    (h : s.p 63999967 * exhausted ≤ a.total) (ho : other ≤ 1 / 20)
    (he : 1 - success ≤ exhausted + other + s.p (-32) + s.p (-31360000)) :
    4 / 5 ≤ success := by
  have hex : exhausted ≤ s.p (-3) := by
    apply le_of_mul_le_mul_left _ (s.positive 63999967)
    rw [s.mul]
    exact h.trans (total_bound a)
  linarith [s.small (show (-3:ℤ) < 0 by decide), s.small (show (-32:ℤ) < 0 by decide),
    s.small (show (-31360000:ℤ) < 0 by decide)]

end FiniteMenu.Padding

variable {Ω Code Q A R Y ι B σ τ : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] [Fintype R] {T d : ℕ}
    (P : Problem Ω Code Q A R Y S)

namespace Prior.Rule
variable (π : Law Ω ι) (F : Rule ι Q R Y B σ S) (z : σ)

theorem plan_at (s : Scale) (hd : s.p 63999967 ≤ d) (a : Accounts s)
    (bill : Point ι R B T → ℝ)
    (nn : ∀ w, 0 < (F.distribution P π z T).p w → 0 ≤ bill w)
    (charge : Movement.avg (F.distribution P π z T) bill ≤ a.total)
    (guards : prob (F.distribution P π z T).p (F.rejected P π z) ≤ 1 / 20 + s.p (-32))
    (close : ∀ w, 0 < (F.distribution P π z T).p w → ¬ F.rejected P π z w →
      bill w < s.p 63999968 →
        ((F.snapshot P π z T w).paid.length : ℝ) ≤ bill w ∧
        F.reliable P π (s.p (-31360000)) (F.snapshot P π z T w)) :
    ∃ (m : ℕ) (μ : Law (Policy Q R Y S [] d T) (Fin m)),
      4 / 5 ≤ μ.mean (fun p => π.mean (fun y => chance P P.prob y p)) := by
  have tail : s.p 63999967 *
      prob (F.distribution P π z T).p (fun w => s.p 63999967 ≤ bill w) ≤ a.total := by
    change s.p 63999967 * Movement.avg (F.distribution P π z T)
      (Movement.flag (fun w => s.p 63999967 ≤ bill w)) ≤ _
    rw [← avg_scale]
    refine le_trans (avg_mono _ ?_) charge
    intro w hw
    unfold Movement.flag
    split
    · rwa [mul_one]
    · simpa using nn w hw
  refine (F.machine P π.sample).compile_law P π (State.initial π z) T d ?_
  apply FiniteMenu.Padding.prior_bound a tail (le_refl (1 / 20))
  have hl := F.losses P π z d (s.nn (-31360000))
    (fun w => s.p 63999967 ≤ bill w) (by
      intro w hw hc h
      have h' : bill w < s.p 63999967 := lt_of_not_ge h
      obtain ⟨hpaid,hrel⟩ := close w hw hc (h'.trans_le (s.mono (by decide)))
      exact ⟨Nat.cast_le.mp (hpaid.trans (h'.le.trans hd)), hrel⟩)
  apply le_trans hl
  rw [add_assoc _ (1 / 20)]
  gcongr

end Prior.Rule

namespace InformationCost.Macro

variable (M : Macro ι Q R Y B σ τ S) (π : Law Ω ι) (z : σ)
    (s : Scale) (T : ℕ)
    (I J : ℕ → State ι Q σ → Prop)
    (posted price : State ι Q σ → ℝ)

/-- Same terminal hypotheses as policy, with a custom hard limit. -/
theorem policy_at (hd : s.p 63999967 ≤ d)
    (initial : I 0 (State.initial π z)) (safe : J 0 (State.initial π z))
    (h : M.maintains P π.sample False I T)
    (hc : M.maintains P π.sample True J T)
    (baseline : posted (State.initial π z) ≤ 0)
    (debit : M.increments P π I posted price T)
    (covers : ∀ r, I T r → r.positive → (r.paid.length : ℝ) ≤ posted r)
    (correct : ∀ r, I T r → J T r → ∀ hr : r.positive,
      posted r < s.p 63999968 → M.solves P π s r hr)
    (ledger : ∃ a : Accounts s, M.expected P π z T price = a.total)
    (guards : prob (M.history P π z T).μ.p ((M.rule P π.sample).rejected P π (.ready z))
      ≤ 1 / 20 + s.p (-32)) :
    ∃ (m : ℕ) (μ : Law (Policy Q R Y S [] d T) (Fin m)),
      4 / 5 ≤ μ.mean (fun p => π.mean (fun y => chance P P.prob y p)) := by
  obtain ⟨a,he⟩ := ledger
  refine (M.rule P π.sample).plan_at P π (.ready z) s hd a (M.total P π z T price)
    ?_ he.le guards ?_
  · intro w hw
    obtain ⟨r,_,hi,hr,hs⟩ :=
      M.statement_of_account P π z T I posted price initial h baseline debit w hw
    exact (Nat.cast_nonneg _).trans ((covers r hi hr).trans hs)
  · intro w hw hclean hbill
    obtain ⟨r,eq,hi,hr,hs⟩ :=
      M.statement_of_account P π z T I posted price initial h baseline debit w hw
    have hj := M.invariant P True J π z safe hc (List.ofFn w.2) (by simp)
      ((M.rule P π.sample).terminal_positive P π (.ready z) w hw)
      (fun _ => not_not.mp hclean)
    rw [List.length_ofFn, eq] at hj
    obtain ⟨G,hm,hok⟩ := correct r hi hj hr (hs.trans_lt hbill)
    rw [Rule.final_state,eq]
    exact ⟨(covers r hi hr).trans hs,
      (M.rule P π.sample).reliable_of_retained P π (start r) G (fun _ => hm) hok⟩

end InformationCost.Macro
end
end SFM
