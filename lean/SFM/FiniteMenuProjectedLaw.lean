module

public import SFM.FiniteMenuOptIn
public import SFM.FiniteMenuLeaves

/-!
# Projecting a measured program with pathwise guarantees

Projection already preserves every signed payoff. Here we additionally
transport all paid certificates, even for impossible paths, and the
postconditions at every leaf of a legal input. For a reported scalar,
the projected answer itself is a rational affine form on the original
addresses, with the same evaluation.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels MeasuredSample Simulation
open scoped Classical
noncomputable section

variable {P Q I J Y Z : Type} {k : List P} {h : List Q} {q b : ℕ}
    {F : Finset (Form Q)} {G : Finset (Form P)}

theorem map_safe (u : Y → Z) {v : List Q → Z → Prop} (t : Tree (menu F) Y h q b)
    (hs : Safe (fun h c => v h (u c)) t) : Safe v (InternalPrice.report u t) := by
  induction t with
  | output y => exact hs
  | query a next ih =>
    rw [InternalPrice.report, Safe]
    exact fun r => ih r (hs r)
  | signal s next ih =>
    rw [InternalPrice.report, Safe]
    exact fun z => ih z (hs z)

theorem map_every [Fintype Q] (u : Y → Z) (x : Q → ℝ) {v : Z → Prop}
    (t : Tree (menu F) Y h q b) (hs : EveryLeaf (menu F) x (v ∘ u) t) :
    EveryLeaf (menu F) x v (InternalPrice.report u t) := by
  induction t with
  | output y => exact hs
  | query a next ih =>
    rw [InternalPrice.report, EveryLeaf]
    exact ih _ hs
  | signal s next ih =>
    rw [InternalPrice.report, EveryLeaf]
    exact fun z => ih z (hs z)

namespace Projected

variable [Fintype P] {M : Menu P I J} {φ : P → Q} {o : Option Q}
    (e : Projected M φ o F)

theorem safe (hk : ∀ p ∈ k, φ p ∈ h) (ho : (offset o).Supported h)
    {s : List P → Y → Prop} {t : List Q → Y → Prop} (p : Tree M Y k q b)
    (hs : Safe s p) (hm : ∀ k h, (∀ p ∈ k, φ p ∈ h) → (offset o).Supported h →
      ∀ y, s k y → t h y) : Safe t (e.policy hk ho p) := by
  induction p generalizing h with
  | output y => exact hm _ _ hk ho y hs
  | query p next ih =>
    rw [policy, Safe]
    intro r
    exact ih _ (extend hk) (keep ho) (hs _)
  | signal a next ih =>
    rw [policy, Safe]
    exact fun u => ih u hk ho (hs u)

variable [Fintype Q]

theorem every (hk : ∀ p ∈ k, φ p ∈ h) (ho : (offset o).Supported h)
    {x : Q → ℝ} {t : Y → Prop} (p : Tree M Y k q b)
    (hs : EveryLeaf M (localTable φ o x) t p) :
    EveryLeaf (menu F) x t (e.policy hk ho p) := by
  induction p generalizing h with
  | output y => exact hs
  | query p next ih =>
    rw [policy, EveryLeaf]
    have he := e.decode_eq (extend (p := p) hk) (keep ho) x
    unfold observe at he
    rw [he]
    exact ih _ (extend hk) (keep ho) hs
  | signal a next ih =>
    rw [policy, EveryLeaf]
    exact fun u => ih u hk ho (hs u)

end Projected

variable {α : Type} [Fintype α] [DecidableEq α] [Fintype Q]
  {G : Finset (Form (Finset α))} {φ : Finset α → Q} {o : Option Q}
  {h : List Q} {l : History α}

def projectAnswer (φ : Finset α → Q) (o : Option Q) (a : Form (Finset α) × Z) :
    Form Q × Z := (project φ o a.1, a.2)

def atTable (x : Q → ℝ) (a : Form Q × Z) := (a.1.eval x, a.2)

omit [DecidableEq α] in
theorem eval_answer (φ : Finset α → Q) (o : Option Q) (x : Q → ℝ) :
    (atTable x ∘ projectAnswer (Z := Z) φ o) =
      (report α Z).eval (localTable φ o x) := by
  funext c
  exact Prod.ext (eval_project φ o c.1 x) rfl

/-- A realization on the physical table requires no assumed origin value.
Either no origin is subtracted, or its address has already been read. -/
theorem realize_with_output (e : Projected (menu G) φ o F)
    (hl : ∀ u ∈ l, φ u ∈ h) (ho : (offset o).Supported h)
    {s : Table α → SampleGrid.Program α (ℝ × Z)}
    (p : Strategy G (report α Z) l q b) (hp : Realizes (report α Z) s p) :
    ∃ t : Menu.Signs ↥F → Tree (menu F) (Form Q × Z) h q b,
      (∀ r, Safe (fun h c => c.1.Supported h ∧ c.1 ∈
        projections Q (replyForms (fun y : (report α Z).Code => y.1) p)) (t r)) ∧
      ∀ x : Q → ℝ, IsSubmodular (localTable φ o x) →
        (∀ g, payoff (menu F) x (g ∘ atTable x) (t (observe F x h)) =
          SampleGrid.Program.mean (localTable φ o x) g (s (localTable φ o x))) ∧
        ∀ T, Bucket.Every (localTable φ o x) T (s (localTable φ o x)) →
          EveryLeaf (menu F) x (T ∘ atTable x) (t (observe F x h)) := by
  let t := fun r : Menu.Signs ↥F => InternalPrice.report (projectAnswer (Z := Z) φ o)
    (e.policy hl ho (p (e.decode l r)))
  refine ⟨t, fun r => ?_, fun x hx => ?_⟩
  · apply map_safe
    have hs := replyForms_attach (fun y : (report α Z).Code => y.1) p (e.decode l r)
      (hp.1 (e.decode l r))
    exact e.safe hl ho _ hs (fun _ _ hk hu y hy =>
      ⟨project_supported hy.1.1 hk hu, project_mem hy.2 _ _⟩)
  · obtain ⟨hpay,hpath⟩ := hp.2 _ hx
    have he : e.decode l (observe F x h) = observe G (localTable φ o x) l := e.decode_eq hl ho x
    dsimp only [t]
    rw [he]
    constructor
    · intro g
      rw [InternalPrice.payoff_report]
      have ht := e.policy_payoff x ((g ∘ atTable x) ∘ projectAnswer (Z := Z) φ o)
        hl ho (p (observe G (localTable φ o x) l))
      refine ht.trans ?_
      rw [Function.comp_assoc, eval_answer]
      exact hpay g
    · intro T hT
      apply map_every
      rw [Function.comp_assoc, eval_answer]
      exact e.every hl ho _ (hpath T hT)

/-- A realization on the physical table requires no assumed origin value.
Either no origin is subtracted, or its address has already been read. -/
theorem realize_projected (e : Projected (menu G) φ o F)
    (hl : ∀ u ∈ l, φ u ∈ h) (ho : (offset o).Supported h)
    {s : Table α → SampleGrid.Program α (ℝ × Z)}
    (p : Strategy G (report α Z) l q b) (hp : Realizes (report α Z) s p) :
    ∃ t : Menu.Signs ↥F → Tree (menu F) (Form Q × Z) h q b,
      (∀ r, Safe (fun h c => c.1.Supported h) (t r)) ∧
      ∀ x : Q → ℝ, IsSubmodular (localTable φ o x) →
        (∀ g, payoff (menu F) x (g ∘ atTable x) (t (observe F x h)) =
          SampleGrid.Program.mean (localTable φ o x) g (s (localTable φ o x))) ∧
        ∀ T, Bucket.Every (localTable φ o x) T (s (localTable φ o x)) →
          EveryLeaf (menu F) x (T ∘ atTable x) (t (observe F x h)) := by
  obtain ⟨t,hs,ht⟩ := realize_with_output e hl ho p hp
  exact ⟨t,fun r => safe_implies (hs r) (fun _ _ hc => hc.1),ht⟩
end
end SFM.FiniteMenu

