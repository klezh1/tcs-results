module

public import SFM.PriorBatchBill

/-!
# From boundary certificates to a capped policy

At a clean return it suffices to solve the rows in a single retained
event of high posterior mass. Accounting continues even on paths that
fail virtual checks. In both arguments the full last batch is included.
-/

@[expose] public section
namespace SFM.InformationCost.Macro
open Finset Prior Movement Budget
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] {T t : ℕ}
    (P : Kernels.Problem Ω Code Q A R Y S) (M : Macro ι Q R Y B σ τ S)
    (π : Kernels.Law Ω ι) (z : σ)

variable [Fintype R] (s : Scale) (T : ℕ)
    (I J : ℕ → State ι Q σ → Prop)
    (posted price : State ι Q σ → ℝ)

def solves (r : State ι Q σ) (hr : r.positive) : Prop :=
  ∃ G : ι → Prop, prob (r.rows hr).p (fun i => ¬ G i) ≤ s.p (-31360000) ∧
    ∀ i, 0 < r.weight i → G i → P.valid (P.tag (π.sample i)) (M.result r)

theorem statement_of_account (initial : I 0 (State.initial π z))
    (h : M.maintains P π.sample False I T)
    (baseline : posted (State.initial π z) ≤ 0)
    (debit : M.increments P π I posted price T)
    (a : Point ι R B T) (ha : 0 < (M.history P π z T).μ.p a) :
    ∃ r, (M.rule P π.sample).read P π (.ready z) (List.ofFn a.2) = start r ∧
      I T r ∧ r.positive ∧ posted r ≤ M.total P π z T price a := by
  have hp := (M.rule P π.sample).terminal_positive P π (.ready z) a ha
  obtain ⟨r,he,hr⟩ := M.terminal P False I π z initial h (List.ofFn a.2)
    (by simp) hp (fun f => f.elim)
  rw [he] at hp
  exact ⟨r,he,hr,hp,(M.telescope P π z I posted price initial h debit a ha r he).trans
    (add_le_of_nonpos_left baseline)⟩

open Kernels Certificate

theorem policy (initial : I 0 (State.initial π z)) (safe : J 0 (State.initial π z))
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
    ∃ (m : ℕ) (μ : Law (Policy Q R Y S [] (depth s) T) (Fin m)),
      4 / 5 ≤ μ.mean (fun p => π.mean (fun y => chance P P.prob y p)) := by
  obtain ⟨a,he⟩ := ledger
  refine (M.rule P π.sample).plan P π (.ready z) s a (M.total P π z T price)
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

end
end SFM.InformationCost.Macro
