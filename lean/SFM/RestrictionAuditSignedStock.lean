module

public import SFM.RestrictionAuditSignedReader

/-!
# Fixing the exterior experiment alphabet before any prior

A local compilation yields one finite tree for each possible initial
reply. List the forms used by the local menu, including its ratio coins,
and all possible terminal coefficient forms. Take the maximum projected
height over all maps and offsets. This number and the bit allowance can
be maximized over any finite public family of designs.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Signed
open Finset Kernels FiniteMenu MeasuredSample PriceTransport
open scoped Classical
noncomputable section

variable {α I : Type} [Fintype α] [DecidableEq α]
    {h : History α} {d : PairDraw (Table α) I} {q : ℕ}

structure Script (h : History α) (d : PairDraw (Table α) I) (q : ℕ) where
  F : MeasuredSample.Forms α
  signals : ℕ
  strategy : Strategy F (reader α I) h q signals
  safe : ∀ r, Safe (reader α I).paid (strategy r)
  payoff : ∀ f, IsSubmodular f → ∀ g : Reading I → ℝ,
    Simulation.payoff (menu F) f (fun c => g ((reader α I).eval f c))
      (strategy (observe F f h)) = d.payoff f g

theorem script_of_compiles (hc : Compiles h q (reader α I) d.payoff) :
    Nonempty (Script h d q) := by
  obtain ⟨F,b,hb⟩ := hc
  obtain ⟨p,hs,hp⟩ := hb F (Subset.refl _) h (List.Subset.refl _)
  exact ⟨⟨F,b,p,hs,hp⟩⟩

namespace Script
variable (A : Script h d q)

def leaves := replyForms (fun c : (reader α I).Code => c.2) A.strategy

def stock (Q : Type) [Fintype Q] :=
  projections Q (forms (menu A.F)) ∪ projections Q A.leaves

def height (Q : Type) [Fintype Q] := (A.stock Q).sup size

variable {Q Ω : Type} [Fintype Q] {φ : Finset α → Q} {o : Option Q}
    {F K : Finset (Form Q)} {paid : List Q}
    {ν : SlabSlack.Law Ω} {legal : (Q → ℝ) → Prop} {x : Ω → {a // legal a}}

def pushAnswer (φ : Finset α → Q) (o : Option Q) (c : (reader α I).Code) : Code Q I :=
  (c.1, project φ o c.2)

omit [DecidableEq α] in
theorem read_push (φ : Finset α → Q) (o : Option Q) (a : Q → ℝ) :
    read a ∘ pushAnswer (I := I) φ o = (reader α I).eval (localTable φ o a) := by
  funext c
  exact Prod.ext rfl (eval_project φ o c.2 a)

theorem physical (hF : A.stock Q ⊆ F) (hK : F ⊆ K)
    (hl : ∀ a ∈ h, φ a ∈ paid) (ho : (offset o).Supported paid)
    (r : Menu.Signs ↥K) (hr : ∀ i ∈ ν.support, observe K (x i).val paid = r)
    (hs : ∀ i ∈ ν.support, IsSubmodular (localTable φ o (x i).val)) :
    Nonempty (Reader ν x (fun i => localTable φ o (x i).val) paid d F K q A.signals) := by
  let e := Projected.of_subset (menu A.F) φ o (subset_union_left.trans (hF.trans hK))
  let t := A.strategy (e.decode h r)
  refine ⟨⟨InternalPrice.report (pushAnswer φ o) (e.policy hl ho t),?_,?_⟩⟩
  · apply map_safe
    have hv := replyForms_attach (fun c : (reader α I).Code => c.2) A.strategy
      (e.decode h r) (A.safe _)
    exact e.safe hl ho _ hv (fun _ _ hk hu c hc =>
      ⟨hF (mem_union_right _ (project_mem hc.2 φ o)),project_supported hc.1.2 hk hu⟩)
  · intro i hi g
    dsimp only [t]
    rw [InternalPrice.payoff_report, e.policy_payoff, ← hr i hi, e.decode_eq hl ho,
      Function.comp_assoc, read_push]
    exact A.payoff _ (hs i hi) g

variable {n : ℕ} (P : Global n)

theorem global_stock (ha : A.height (Finset (Fin n)) ≤ P.bound) :
    A.stock (Finset (Fin n)) ⊆ P.aggregate :=
  fun _ hf => P.sums_in (P.measured_sums (P.bounded ((le_sup hf).trans ha)))

theorem global_reader {φ : Finset α → Finset (Fin n)} {o : Option (Finset (Fin n))}
    {paid : List (Finset (Fin n))}
    {x : Ω → {f : Finset (Fin n) → ℝ // IsSubmodular f}}
    (ha : A.height (Finset (Fin n)) ≤ P.bound)
    (hl : ∀ a ∈ h, φ a ∈ paid) (ho : (offset o).Supported paid)
    (r : Menu.Signs P.I) (hr : ∀ i ∈ ν.support, observe P.target (x i).val paid = r)
    (hs : ∀ i ∈ ν.support, IsSubmodular (localTable φ o (x i).val)) :
    Nonempty (Reader ν x (fun i => localTable φ o (x i).val) paid d
      P.aggregate P.target q A.signals) :=
  A.physical (A.global_stock P ha) P.aggregate_in hl ho r hr hs

end Script

end
end SFM.RestrictionAudit.Signed
