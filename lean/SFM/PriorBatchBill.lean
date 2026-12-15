module

public import SFM.PriorBatchSafety
public import SFM.InformationCostLocal

/-!
# Expected bill of committed launches

An initial installation is counted once per epoch. Low-support members
and full repairs have separate unit charges. The allowance for a test
is paid even when the batch takes the process past the horizon.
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

open Information RestrictionAudit
/-- The four launch counts, before multiplication by a unit cost.
A birth can prepay all later initial installations within that epoch. -/
structure Meter (ι Q σ : Type) where
  test : State ι Q σ → ℝ
  birth : State ι Q σ → ℝ
  installed : State ι Q σ → ℝ
  reset : State ι Q σ → ℝ

def Meter.price (A : Meter ι Q σ) (s : Scale) (u : State ι Q σ) :=
  A.test u + (s.p 1 * s.p 31999936) * A.birth u +
    s.p 1 * A.installed u + (s.p 1 * s.p 24277718) * A.reset u

variable [Fintype R] (A₀ : Meter ι Q σ) (s : Scale) (T : ℕ)

omit [Fintype ι] [Fintype R] in
theorem price_eq (u : State ι Q (Mode ι Q R Y B σ τ S)) :
    charge (A₀.price s) u =
      charge A₀.test u + (s.p 1 * s.p 31999936) * charge A₀.birth u +
        s.p 1 * charge A₀.installed u + (s.p 1 * s.p 24277718) * charge A₀.reset u := by
  rcases u with ⟨d,b,w⟩
  cases d with
  | ready _ => rfl
  | busy _ => simp [charge]

omit [Fintype R] in
theorem bill_eq (a : Point ι R B T) :
    M.total P π z T (A₀.price s) a =
      M.total P π z T A₀.test a + (s.p 1 * s.p 31999936) * M.total P π z T A₀.birth a +
        s.p 1 * M.total P π z T A₀.installed a +
          (s.p 1 * s.p 24277718) * M.total P π z T A₀.reset a := by
  simp only [total,price_eq,sum_add_distrib,mul_sum]

def expected (price : State ι Q σ → ℝ) :=
  Movement.avg (M.history P π z T).μ (M.total P π z T price)

theorem expected_bill :
    M.expected P π z T (A₀.price s) =
      M.expected P π z T A₀.test + s.p 1 * s.p 31999936 * M.expected P π z T A₀.birth +
      s.p 1 * M.expected P π z T A₀.installed +
      s.p 1 * s.p 24277718 * M.expected P π z T A₀.reset := by
  unfold expected
  conv_lhs =>
    arg 2
    ext a
    rw [bill_eq]
  rw [avg_add,avg_add,avg_add,avg_scale,avg_scale,avg_scale]

variable {ε : Type} [Fintype ε] {C n : ℕ} (D : Source ι Q σ ε)
    (X : ι → Finset (Fin n)) (I : ℕ → State ι Q σ → Prop)

def erased :=
  Journal.erasureMass (M.history P π z T) (D.log P M π z).erase

/-- Combining four accounts on one execution law. The information
bound is applied to the proposed plans before estimating the test cost.
Membership and reset counts may use the solved feedback inequality. -/
theorem accounts (bounds : Bounds s (Index n) n C (horizon (Index n) T))
    (initial : I 0 (State.initial π z)) (h : M.maintains P π.sample False I T)
    (hs : D.stores P π.sample M z)
    (profit : D.profitable P M π (bits X) s n T (s.p (-960000)) A₀.test I)
    {epochs : ℝ} (cycle : Feedback s epochs (M.erased P π z T D))
    (births : M.expected P π z T A₀.birth ≤ epochs)
    (added : M.expected P π z T A₀.installed ≤ s.p 63776000)
    (repairs : M.expected P π z T A₀.reset ≤ s.p 34624000) :
    ∃ a : Accounts s, M.expected P π z T (A₀.price s) = a.total := by
  let a : Accounts s := {
    epochs := epochs
    rejected := M.erased P π z T D
    cycle := cycle
    tests := M.expected P π z T A₀.test
    births := s.p 1 * s.p 31999936 * M.expected P π z T A₀.birth
    inserted := s.p 1 * M.expected P π z T A₀.installed
    repairs := s.p 1 * s.p 24277718 * M.expected P π z T A₀.reset
    tests_le := D.tests_le P M π z (bits X) s n T _ A₀.test I bounds
      (s.positive (-960000)) hs initial h profit
    births_le := mul_le_mul_of_nonneg_left births (mul_nonneg (s.nn _) (s.nn _))
    inserted_le := mul_le_mul_of_nonneg_left added (s.nn _)
    repairs_le := (mul_le_mul_of_nonneg_left repairs
      (mul_nonneg (s.nn _) (s.nn _))).trans_eq (mul_right_comm _ _ _) }
  exact ⟨a,M.expected_bill P π z A₀ s T⟩

end
end SFM.InformationCost.Macro
