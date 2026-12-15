module

public import SFM.RestrictionAuditDecision
public import SFM.InformationCostMacroTests
public import SFM.PriorGuardCost

/-!
# Single-step plans for permanent identifications

The test runs once, releases the successful restriction on equality,
and goes to the absorbing state on failure. Its risk is measured on
the posterior at the preceding public boundary.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Ground.Move

open Finset Movement Prior Kernels InformationCost
open scoped Classical
noncomputable section

variable {n : ℕ} {g : Ground n} {ι Q R B σ τ Ω A Y Code : Type}
    {S : List Q → Type} [Fintype B] (m : Move g) (X : ι → Finset (Fin n))
    (u : State ι Q σ) (onPass : Ground n → σ) (onFail : σ) (t : τ) (y : Y)
    (P : Problem Ω Code Q A R Y S) (x : ι → Ω)

def test : Action ι Q B S u.paid := .check fun i => decide (m.agrees (X i))

def plan : InformationCost.Plan ι Q R Y B σ τ S :=
  InformationCost.Plan.single u (m.test X u) t y fun l _ =>
    match l with
    | [.inr (.inl true)] => onPass m.next
    | _ => onFail

local notation "D" => (m.decision (R := R) (B := B) (S := S) X u onPass onFail)
local notation "p₀" => (m.plan (R := R) (B := B) (S := S) X u onPass onFail t y)

theorem plan_length : (p₀).length = 1 := rfl

theorem plan_first : (p₀).first u = m.test X u :=
  InformationCost.Plan.single_first _ _ _ _ _

theorem plan_finish (e : Letter R B) :
    (p₀).finish P x u [e] = (D).advance P x e := by
  rw [InformationCost.Plan.finish_one]
  simp only [InformationCost.Plan.after, plan_first]
  rcases e with r | b | a
  · rfl
  · cases b <;> rfl
  · rfl

theorem plan_free (l : List (Letter R B)) (hl : l.length = (p₀).length) :
    (p₀).calls u l = 0 := by
  rw [plan_length, List.length_eq_one_iff] at hl
  obtain ⟨e, rfl⟩ := hl
  change ((p₀).first u).calls + 0 = 0
  rw [plan_first]
  rfl

theorem plan_spends (dim : σ → ℕ) (h : dim u.data = g.size)
    (hs : dim (onPass m.next) = m.next.size) (hf : dim onFail = 0)
    (l : List (Letter R B)) (hl : l.length = (p₀).length) :
    1 + dim ((p₀).finish P x u l).data ≤ dim u.data := by
  rw [plan_length, List.length_eq_one_iff] at hl
  obtain ⟨e, rfl⟩ := hl
  rw [plan_finish, h]
  have hn := m.next_size
  rcases e with r | b | a
  · change 1 + dim onFail ≤ g.size
    omega
  · cases b
    · change 1 + dim onFail ≤ g.size
      omega
    · change 1 + dim (onPass m.next) ≤ g.size
      omega
  · change 1 + dim onFail ≤ g.size
    omega

theorem plan_increment (dim : σ → ℕ) (h : dim u.data = g.size)
    (hs : dim (onPass m.next) = m.next.size) (hf : dim onFail = 0)
    (l : List (Letter R B)) (hl : l.length = (p₀).length) :
    1 ≤ (-(dim ((p₀).finish P x u l).data : ℝ)) - (-(dim u.data : ℝ)) := by
  have he := m.plan_spends X u onPass onFail t y P x dim h hs hf l hl
  have hh : 1 + (dim ((p₀).finish P x u l).data : ℝ) ≤ dim u.data := by exact_mod_cast he
  linarith only [hh]

variable [Fintype ι]

theorem plan_preserves (π : Kernels.Law Ω ι) (hu : u.positive) (h : g.Valid u.weight X)
    (l : List (Letter R B)) (hl : l.length = (p₀).length)
    (hk : (p₀).passes u l) (hp : ((p₀).finish P π.sample u l).positive) :
    ((p₀).finish P π.sample u l).data = onPass m.next ∧
    m.next.Valid ((p₀).finish P π.sample u l).weight X := by
  rw [plan_length, List.length_eq_one_iff] at hl
  obtain ⟨e, rfl⟩ := hl
  rw [plan_finish] at hp ⊢
  rw [InformationCost.Plan.passes_cons P π.sample, plan_first] at hk
  have he := m.success X u onPass onFail P π e hu hk.1 hp h
  exact ⟨he.1,he.2.2⟩

theorem test_risk (hu : u.positive) :
    prob (u.rows hu).p (m.test (B := B) (S := S) X u).fault =
      distance (u.rows hu) X (g.origin m.first) (g.origin m.second) :=
  m.risk (R := Unit) (B := B) (S := S) X u (fun _ => u.data) u.data hu

end
end SFM.RestrictionAudit.Ground.Move
