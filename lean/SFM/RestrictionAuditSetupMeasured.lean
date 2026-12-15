module

public import SFM.RestrictionAuditSetupUniform

/-!
# Keeping the calibration charge available for the next comparison

Its affine form must be in the measured stock, so later stages can
sum it with the calibrated correction and use that total in the
progress denominator.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup.Offer
open Finset Kernels MeasuredSample PriceTransport FiniteMenu
open scoped Classical
noncomputable section

variable {α Y : Type} [Fintype α] [DecidableEq α]
    (C : Finset (Offer α Y)) (Q B : ℕ)
    {n q b : ℕ} {A : Offer α Y} {h : History α} (P : Global n)

theorem measured_reader {Ω : Type} {ν : SlabSlack.Law Ω}
    {φ : Finset α → Finset (Fin n)} {o : Option (Finset (Fin n))}
    {paid : List (Finset (Fin n))}
    {x : Ω → {f : Finset (Fin n) → ℝ // IsSubmodular f}}
    (ht : Timed h q b A.decoder A.joint) (hc : A ∈ C)
    (hq : q ≤ Q) (hb : b ≤ B) (ha : height C Q B n ≤ P.bound)
    (hl : ∀ a ∈ h, φ a ∈ paid) (ho : (offset o).Supported paid)
    (r : Menu.Signs P.I) (hr : ∀ i ∈ ν.support, observe P.target (x i).val paid = r)
    (hs : ∀ i ∈ ν.support, IsSubmodular (localTable φ o (x i).val)) :
    Nonempty (A.Reader ν x φ o paid P.measured P.target q b) := by
  let z : Case C Q B := ⟨(h.toFinset,⟨A,hc⟩,⟨q,Nat.lt_succ_of_le hq⟩,
    ⟨b,Nat.lt_succ_of_le hb⟩),ht.extend (canonical_list _)⟩
  have hz : (choose C Q B z).height (Finset (Fin n)) ≤ P.bound :=
    (le_sup (f := fun u => (choose C Q B u).height (Finset (Fin n))) (mem_univ z)).trans ha
  have hc' : (choose C Q B z).stock (Finset (Fin n)) ⊆ P.measured :=
    fun _ hw => P.bounded ((le_sup hw).trans hz)
  exact (choose C Q B z).physical hc' (P.measured_sums.trans (P.sums_in.trans P.aggregate_in))
    (fun a hw => hl a (from_list _ hw)) ho r hr hs

end
end SFM.RestrictionAudit.Setup.Offer
