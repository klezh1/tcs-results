module

public import SFM.RestrictionAuditSetupTrace
public import SFM.RestrictionAuditSetupOffer

/-!
# One physical menu for the complete family of setup offers

The finite maximization includes every paid set and both exact path
budgets. It uses the full terminal labels of each chosen strategy,
including outputs on impossible transcripts. None of these choices
depends on the input distribution.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup.Offer
open Finset Kernels MeasuredSample PriceTransport FiniteMenu
open scoped Classical
noncomputable section

variable {α Y : Type} [Fintype α] [DecidableEq α]
    (C : Finset (Offer α Y)) (Q B : ℕ)

abbrev Case := {z : Finset (Finset α) × ↥C × Fin (Q+1) × Fin (B+1) //
  Timed z.1.toList z.2.2.1.val z.2.2.2.val z.2.1.val.decoder z.2.1.val.joint}

def choose (z : Case C Q B) : z.val.2.1.val.Script z.val.1.toList
    z.val.2.2.1.val z.val.2.2.2.val :=
  Classical.choice (script _ z.property)

def height (n : ℕ) :=
  univ.sup fun z : Case C Q B => (choose C Q B z).height (Finset (Fin n))

variable {n q b : ℕ} {A : Offer α Y} {h : History α} (P : Global n)

theorem bounded (ht : Timed h q b A.decoder A.joint) (hc : A ∈ C)
    (hq : q ≤ Q) (hb : b ≤ B) (ha : height C Q B n ≤ P.bound) :
    ∃ D : A.Script h.toFinset.toList q b, D.stock (Finset (Fin n)) ⊆ P.aggregate := by
  let z : Case C Q B := ⟨(h.toFinset,⟨A,hc⟩,⟨q,Nat.lt_succ_of_le hq⟩,
    ⟨b,Nat.lt_succ_of_le hb⟩),ht.extend (canonical_list _)⟩
  have hz : (choose C Q B z).height (Finset (Fin n)) ≤ P.bound :=
    (le_sup (f := fun u => (choose C Q B u).height (Finset (Fin n))) (mem_univ z)).trans ha
  exact ⟨choose C Q B z,fun _ hw =>
    P.sums_in (P.measured_sums (P.bounded ((le_sup hw).trans hz)))⟩

theorem global_reader {Ω : Type} {ν : SlabSlack.Law Ω}
    {φ : Finset α → Finset (Fin n)} {o : Option (Finset (Fin n))}
    {paid : List (Finset (Fin n))}
    {x : Ω → {f : Finset (Fin n) → ℝ // IsSubmodular f}}
    (ht : Timed h q b A.decoder A.joint) (hc : A ∈ C)
    (hq : q ≤ Q) (hb : b ≤ B) (ha : height C Q B n ≤ P.bound)
    (hl : ∀ a ∈ h, φ a ∈ paid) (ho : (offset o).Supported paid)
    (r : Menu.Signs P.I) (hr : ∀ i ∈ ν.support, observe P.target (x i).val paid = r)
    (hs : ∀ i ∈ ν.support, IsSubmodular (localTable φ o (x i).val)) :
    Nonempty (A.Reader ν x φ o paid P.aggregate P.target q b) := by
  obtain ⟨D,hD⟩ := bounded C Q B P ht hc hq hb ha
  exact D.physical hD P.aggregate_in (fun a hw => hl a (from_list _ hw)) ho r hr hs

end
end SFM.RestrictionAudit.Setup.Offer
