module

public import SFM.RestrictionAuditPlan

/-!
# Permanent checks at public macro boundaries

A selected ready node launches a low-distance equality test. The risk
calculation uses the state before the test and requires no hypothesis
on its continuation. Busy ticks are never selected. A successful
identification or immediate termination decreases the free dimension
by at least one, including on failed checks.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Ordinary

open Finset Movement Prior InformationCost Budget
open scoped Classical
noncomputable section

variable {n : ℕ} {ι Q R B σ τ Ω A Y Code : Type} {S : List Q → Type}
    [Fintype B] (select : State ι Q σ → Prop)

/-- A permanent check is charged just once at launch. -/
def selected (u : State ι Q (Mode ι Q R Y B σ τ S)) : Prop :=
  match u.data with
  | .ready d => select (repack u d)
  | .busy _ => False

theorem selected_charge (u : State ι Q (Mode ι Q R Y B σ τ S)) :
    Macro.charge (fun r => -flag select r) u = -flag (selected select) u := by
  rcases u with ⟨d,p,w⟩
  cases d with
  | ready a =>
    by_cases h : select ⟨a,p,w⟩ <;> simp [Macro.charge, selected, flag, repack, h]
  | busy _ => simp [Macro.charge, selected, flag]

variable [Fintype ι] (s : Scale) (X : ι → Finset (Fin n))

def Eligible (u : State ι Q σ) (hu : u.positive) (p : Plan ι Q R Y B σ τ S) : Prop :=
  ∃ g : Ground n, ∃ m : Ground.Move g,
    distance (u.rows hu) X (g.origin m.first) (g.origin m.second) < s.p (-32000032) ∧
    p.first u = m.test X u

theorem single {g : Ground n} (m : Ground.Move g) (u : State ι Q σ) (hu : u.positive)
    (hd : distance (u.rows hu) X (g.origin m.first) (g.origin m.second) < s.p (-32000032))
    (t : τ) (y : Y) (f : List (Letter R B) → State ι Q τ → σ) :
    Eligible s X u hu (Plan.single (S := S) u (m.test X u) t y f) :=
  ⟨g,m,hd,Plan.single_first _ _ _ _ _⟩

theorem plan {g : Ground n} (m : Ground.Move g) (u : State ι Q σ) (hu : u.positive)
    (hd : distance (u.rows hu) X (g.origin m.first) (g.origin m.second) < s.p (-32000032))
    (onPass : Ground n → σ) (onFail : σ) (t : τ) (y : Y) :
    Eligible s X u hu (m.plan (R := R) (B := B) (S := S) X u onPass onFail t y) :=
  ⟨g,m,hd,m.plan_first _ _ _ _ _ _⟩

variable (P : Kernels.Problem Ω Code Q A R Y S) (M : Macro ι Q R Y B σ τ S)
    (π : Kernels.Law Ω ι) (z : σ) (I : ℕ → State ι Q σ → Prop) {T : ℕ}

/-- This is the risk premise of Prior.Rule.guard_cost. The host needs
only establish the one-step eligibility condition on selected ready
states satisfying its accounting invariant. -/
theorem risk (initial : I 0 (State.initial π z)) (h : M.maintains P π.sample False I T)
    (offer : ∀ t, t < T → ∀ u, I t u → ∀ hu : u.positive, select u →
      Eligible s X u hu (M.offer u hu)) :
    ∀ l : List (Letter R B), l.length < T →
      (M.rule P π.sample).attempt P π (.ready z) (selected select) l →
      ∀ hu : (M.here P π z l).positive,
        prob ((M.here P π z l).rows hu).p
          (((M.rule P π.sample).step (M.here P π z l)).action.fault) ≤ s.p (-32000032) := by
  intro l hl ht hu
  have hi := M.invariant P False I π z initial h l hl.le hu (fun h => h.elim)
  have hs : selected select (M.here P π z l) := ht.2
  change Macro.certified P π.sample False I T l.length (M.here P π z l) at hi
  generalize M.here P π z l = v at hi hu hs ⊢
  rcases v with ⟨d,p,w⟩
  cases d with
  | busy _ => exact False.elim hs
  | ready a =>
    let u : State ι Q σ := ⟨a,p,w⟩
    have hu' : u.positive := hu
    obtain ⟨g,m,hd,hm⟩ := offer _ hl u hi hu' hs
    change prob (u.rows hu').p (((M.rule P π.sample).step (Macro.start u)).action.fault) ≤ _
    rw [M.step P π.sample (Macro.start u) hu']
    change prob (u.rows hu').p (((M.offer u hu').first u).fault) ≤ _
    rw [hm,m.test_risk]
    exact hd.le

theorem debit {g : Ground n} (m : Ground.Move g)
    (u : State ι Q σ) (onPass : Ground n → σ) (onFail : σ) (t : τ) (y : Y)
    (dim : σ → ℕ) (h : dim u.data = g.size) (hs : dim (onPass m.next) = m.next.size)
    (hf : dim onFail = 0) (l : List (Letter R B))
    (hl : l.length = (m.plan (R := R) (B := B) (S := S) X u onPass onFail t y).length) :
    (dim ((m.plan X u onPass onFail t y).finish P π.sample u l).data : ℝ) ≤
      (dim u.data : ℝ) + -flag select u := by
  have he := m.plan_increment X u onPass onFail t y P π.sample dim h hs hf l hl
  unfold flag
  split <;> linarith only [he]

end
end SFM.RestrictionAudit.Ordinary
