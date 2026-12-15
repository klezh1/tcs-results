module

public import SFM.PriorTelescope
public import SFM.RestrictionAuditMacro

/-!
# Charging only permanent launches

The selected events are defined on ready states. No information on
a partial batch is needed for the dimensional accounting.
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

variable [Fintype R] (I : ℕ → State ι Q σ → Prop)
    (select : State ι Q σ → Prop) (dim : State ι Q σ → ℕ)

open RestrictionAudit.Ordinary

theorem attempts (initial : I 0 (State.initial π z))
    (h : M.maintains P π.sample False I T)
    (debit : M.increments P π I (fun r => (dim r : ℝ)) (fun r => -flag select r) T)
    (a : Point ι R B T) (ha : 0 < (M.history P π z T).μ.p a) :
    (∑ t ∈ range T, flag (fun w : Point ι R B T =>
      (M.rule P π.sample).attempt P π (.ready z) (selected select)
        ((List.ofFn w.2).take t)) a) ≤ (dim (State.initial π z) : ℝ) := by
  let F := M.rule P π.sample
  obtain ⟨r,hr,_⟩ := M.terminal P False I π z initial h (List.ofFn a.2)
    List.length_ofFn (F.terminal_positive P π (.ready z) a ha) (fun f => f.elim)
  have hb := M.telescope P π z I _ _ initial h debit a ha r hr
  have hz := le_trans (Nat.cast_nonneg (α := ℝ) (dim r)) hb
  rw [total, Fin.sum_univ_eq_sum_range (fun i =>
    charge (fun u => -flag select u) (M.node P π z T i a))] at hz
  simp only [selected_charge, sum_neg_distrib, ← sub_eq_add_neg, sub_nonneg] at hz
  refine le_trans (sum_le_sum ?_) hz
  intro t _
  let L := (List.ofFn a.2).take t
  change flag (F.attempt P π (.ready z) (selected select)) L ≤
      flag (selected select) (F.read P π (.ready z) L)
  by_cases hs : selected select (F.read P π (.ready z) L) <;>
    by_cases hc : F.clean P π (.ready z) L <;> simp [flag, Rule.attempt, hc, hs]

theorem attempts_avg (initial : I 0 (State.initial π z))
    (h : M.maintains P π.sample False I T)
    (debit : M.increments P π I (fun r => (dim r : ℝ)) (fun r => -flag select r) T) :
    (∑ t ∈ range T, prob (M.history P π z T).μ.p (fun w =>
      (M.rule P π.sample).attempt P π (.ready z) (selected select)
        ((List.ofFn w.2).take t))) ≤ (dim (State.initial π z) : ℝ) := by
  let μ := (M.history P π z T).μ
  unfold prob
  rw [sum_comm]
  simp only [← mul_sum]
  conv_rhs => rw [← avg_const μ (dim (State.initial π z) : ℝ)]
  exact avg_mono μ (fun w hw => M.attempts P π z I select dim initial h debit w hw)

end
end SFM.InformationCost.Macro
