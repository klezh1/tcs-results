module

public import SFM.RestrictionAuditSetupReport
public import SFM.FiniteMenuGlobal

/-!
# Installing a ticket on actual physical addresses

The policy returns a ticket and a physical affine form. Every terminal
path, including branches of probability zero, pays all addresses for
the form and for the local ticket. The joint law of the ticket and the
evaluated form is preserved for each supported submodular table.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup.Offer
open Finset Kernels FiniteMenu MeasuredSample PriceTransport
open scoped Classical
noncomputable section

variable {α Y Q Ω : Type} [Fintype α] [DecidableEq α] [Fintype Q]
    {A : Offer α Y} {h : History α} {q b : ℕ}
    {φ : Finset α → Q} {o : Option Q} {F K : Finset (Form Q)}
    {ν : SlabSlack.Law Ω} {legal : (Q → ℝ) → Prop} {x : Ω → {a // legal a}}
    {paid : List Q}

def read (f : Q → ℝ) (z : Y × Form Q) : Y × ℝ := (z.1,z.2.eval f)

def paidAt (A : Offer α Y) (φ : Finset α → Q) (o : Option Q)
    (F : Finset (Form Q)) (l : List Q) (z : Y × Form Q) : Prop :=
  z.2 ∈ F ∧ z.2.Supported l ∧ ∃ k, (∀ a ∈ k, φ a ∈ l) ∧
    (offset o).Supported l ∧ (Ticket A.ready).paid k z.1

structure Reader (A : Offer α Y) (ν : SlabSlack.Law Ω) (x : Ω → {a // legal a})
    (φ : Finset α → Q) (o : Option Q) (paid : List Q) (F K : Finset (Form Q)) (q b : ℕ) where
  policy : Tree (menu K) (Y × Form Q) paid q b
  safe : Safe (A.paidAt φ o F) policy
  payoff : ∀ i ∈ ν.support, ∀ g : Y × ℝ → ℝ,
    Simulation.payoff (menu K) (x i).val (g ∘ read (x i).val) policy =
      A.joint (localTable φ o (x i).val) g

namespace Script

variable (D : A.Script h q b)

def leaves := replyForms (fun c : A.decoder.Code => c.2) D.strategy

def stock (Q : Type) [Fintype Q] :=
  projections Q (forms (menu D.F)) ∪ projections Q D.leaves

def height (Q : Type) [Fintype Q] := (D.stock Q).sup size

def pushAnswer (A : Offer α Y) (φ : Finset α → Q) (o : Option Q)
    (c : A.decoder.Code) : Y × Form Q := (c.1,project φ o c.2)

omit [DecidableEq α] in
theorem read_push (A : Offer α Y) (φ : Finset α → Q) (o : Option Q) (a : Q → ℝ) :
    read a ∘ pushAnswer A φ o = A.decoder.eval (localTable φ o a) :=
  funext fun c => Prod.ext rfl (eval_project φ o c.2 a)

theorem physical (hF : D.stock Q ⊆ F) (hK : F ⊆ K)
    (hl : ∀ a ∈ h, φ a ∈ paid) (ho : (offset o).Supported paid)
    (r : Menu.Signs ↥K) (hr : ∀ i ∈ ν.support, observe K (x i).val paid = r)
    (hs : ∀ i ∈ ν.support, IsSubmodular (localTable φ o (x i).val)) :
    Nonempty (A.Reader ν x φ o paid F K q b) := by
  let e := Projected.of_subset (menu D.F) φ o (subset_union_left.trans (hF.trans hK))
  let t := D.strategy (e.decode h r)
  refine ⟨⟨InternalPrice.report (pushAnswer A φ o) (e.policy hl ho t),?_,?_⟩⟩
  · apply map_safe
    have hv := replyForms_attach (fun c : A.decoder.Code => c.2) D.strategy
      (e.decode h r) (D.safe _)
    exact e.safe hl ho _ hv (fun l _ hk hu c hc =>
      ⟨hF (mem_union_right _ (project_mem hc.2 φ o)),project_supported hc.1.2 hk hu,
        l,hk,hu,hc.1.1⟩)
  · intro i hi g
    dsimp only [t]
    rw [InternalPrice.payoff_report,e.policy_payoff,← hr i hi,e.decode_eq hl ho,
      Function.comp_assoc,read_push]
    exact D.payoff _ (hs i hi) g

end Script
end
end SFM.RestrictionAudit.Setup.Offer
