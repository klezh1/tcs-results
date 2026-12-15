module

public import SFM.PriceTransportAdjustmentStock
public import SFM.PriceTransportAdjustmentPaid
public import SFM.InternalPricePilotForms

/-!
# The entries of an installed comparison ledger

The pilot directions are retained as separate addresses. The same
four physical reads are valid for either direction. Canonical ordinal
addresses make the resulting draw independent of the window type.
-/

@[expose] public section
namespace SFM.PriceTransport.Adjustment
open Finset Slab SlabSlack MeasuredSample InternalPrice.PilotRoute BaseField FiniteMenu
open scoped Classical
noncomputable section

variable {α β ι W : Type} [Fintype W] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (S : Setup α ι W) (A : ι → Finset α) (φ : Finset α → Finset β)

def entry (j : S.Address) : Entry α ι where
  cut := S.readAt j
  weight := S.p j.1
  radius := ((S.window j.1).pilot j.2.1).radius j.2.2.1

def ledger := ordinal (entry S)

def correction := draw A φ (ledger S)

omit [DecidableEq α] [Fintype W] [Fintype ι] [DecidableEq ι] in
theorem legal (j : S.Address) : Legal (entry S j) :=
  ⟨((S.window j.1).pilot j.2.1).pos _ j.2.2.1.isLt,(S.prob j.1).1,S.valid j⟩

omit [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem ledger_ok (j) : Legal (ledger S j) := legal S _

variable {S A φ} {n : ℕ} {ρ : Finset α → Finset (Fin n)}
    {G : Global n} {h : History (Fin n)}
    (R : S.Record A ρ G h)

include R

omit [Fintype ι] [DecidableEq ι] in
theorem installed (j : S.Address) : Paid A ρ h (entry S j) := by
  let B := S.window j.1
  let I := B.instr j.2.1
  refine ⟨⟨_,R.prob j.1⟩,⟨_,I.weight_eq (B.time I) j.2.2.1⟩,?_⟩
  let a := B.mask A ρ j.2
  refine ⟨fun _ => a, Public.const h a, fun f => ?_⟩
  exact ⟨B.mask_paid A ρ (R.read j.1) _, B.mask_eval A ρ j.2 f (f (ρ ∅))⟩

omit [Fintype ι] [DecidableEq ι] in
theorem ledger_paid (j) : Paid A ρ h (ledger S j) := installed R _

theorem run [Fintype α] {d : ℕ} (hl : Fintype.card ι ≤ 2^d) (ho : ρ ∅ ∈ h)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hf : ∀ f, IsSubmodular f → IsSubmodular (table ρ f)) :
    Timed h (8*d+4) (2*d + Fintype.card S.Address)
      (reader (Fin n) (Option ι)) (correction S A ρ).payoff := by
  simpa only [Fintype.card_fin,correction] using timed (ledger_paid R) ha hf (ledger_ok S) ho hl

omit R [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem size (j : S.Address) {K : ℕ} (hK : Fintype.card S.Address ≤ K) :
    (entry S j).cut.parts.length ≤ 2^K := by
  let p := (S.window j.1).pilot j.2.1
  let e : Fin p.len ↪ S.Address := ⟨fun k => ⟨j.1,j.2.1,k,true⟩, by
    intro i k h
    simpa using h⟩
  have hm := Fintype.card_le_of_embedding e
  rw [Fintype.card_fin] at hm
  let I := (S.window j.1).instr j.2.1
  change (Path.state p.mask (Pilot.order I.old I.newOrder j.2.2.2) j.2.2.1).length ≤ 2^K
  rw [stage_length]
  exact Nat.pow_le_pow_right (by decide) (j.2.2.1.isLt.le.trans (hm.trans hK))

theorem available [Fintype α] {K : ℕ} (hK : Fintype.card S.Address ≤ K)
    (T : Global n) (ht : T.Sized) (hp : ∀ w, Listed T.numbers (S.p w)) :
    correction S A ρ ∈ stock α (Fin n) ι K T.numbers := by
  refine stock_mem A ρ hK fun j => entry_mem (legal S j) (size j hK) (hp j.1) ?_
  let B := S.window j.1
  let I := B.instr j.2.1
  exact ⟨I.weight (B.time I) j.2.2.1,
    I.weight_mem _ ht (R.capped j.1 _ (B.acts.get_mem j.2.1)) _, I.weight_eq _ _⟩

end
end SFM.PriceTransport.Adjustment
