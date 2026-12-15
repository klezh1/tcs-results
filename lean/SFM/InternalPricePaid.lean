module

public import SFM.FiniteMenuPaidFrame
public import SFM.FiniteMenuInstruction
public import SFM.LiveProgressSite

/-!
# Price forms at a live visit

The normalized restriction offset cancels between the two endpoint
values and twice the incumbent. Thus two endpoint addresses and the
incumbent suffice. Adding the supported width with its depth multiplier
provides the allowance used in the reference lottery.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab SlabSlack Kernels FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {n : ℕ} {α ι σ β Ω : Type}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
  {ν : Law Ω} {f : Ω → Addr n → ℝ} {l : List (Addr n)}
  {ρ : RestrictionAudit.Labels (Fin n) α} {P : Global n}

namespace Site.Measurements
variable {H : Site ν f P.target l ρ D} (V : H.Measurements r t)

theorem endpoint_paid (hn : 2 ≤ P.bound) (i : σ) :
    Reply.Paid (ν := ν) (f := f) (l := l) P.measured
      (fun o => (V.frame.V o).endpointCost i) := by
  let a := RestrictionAudit.expand ρ (D.start i)
  let b := RestrictionAudit.expand ρ (D.start i ∪ D.region i)
  let c := H.incumbent
  have ha : (entry a).Supported l :=
    entry_supported (H.paid _ (RestrictionAudit.start_mem D ρ i))
  have hb : (entry b).Supported l :=
    entry_supported (H.paid _ (RestrictionAudit.end_mem D ρ i))
  have hc : (entry c).Supported l := entry_supported H.known
  refine ⟨_,P.four hn,minus_supported
    (Form.combine_supported ha hb _ _) (Form.combine_supported hc hc _ _),?_⟩
  intro o ho
  change _ = (H.visit r o).endpointCost i
  rw [H.visit_at r o ho,eval_minus,Form.eval_combine,Form.eval_combine,
    eval_entry,eval_entry,eval_entry,Rat.cast_one]
  let z := f o (RestrictionAudit.expand ρ ∅)
  change _ = (f o a - z) + (f o b - z) - 2 * (f o c - z)
  ring

theorem paid_terms (hn : 2 ≤ P.bound) (hc : Fintype.card σ ≤ P.bound)
    (hw : Listed P.numbers t.w) (hg : Listed P.numbers t.g₀) (hk : Listed P.numbers t.κ)
    (hB : Reply.Paid (ν := ν) (f := f) (l := l) P.sums V.B)
    (hM : Reply.Paid (ν := ν) (f := f) (l := l) P.sums V.M)
    (hL : ∀ i, Reply.Paid (ν := ν) (f := f) (l := l) P.measured (fun o => H.L o i)) :
    V.frame.PaidTerms P f l := by
  refine ⟨hc,hw,hg,hk,hB,hM,?_,V.endpoint_paid hn⟩
  intro i
  apply (hL i).congr
  intro o ho
  change _ = (H.visit r o).L i
  rw [H.visit_at r o ho]
  rfl

end Site.Measurements

namespace Frame.PaidTerms
variable {A : Frame D r t Ω} (Y : A.PaidTerms P f l)
include Y

theorem theta_aggregate (h : 2 ≤ P.bound) :
    Reply.Paid (ν := A.ν) (f := f) (l := l) P.aggregate A.θ :=
  Y.theta.mono (expand_mono P.sums P.numbers h)

theorem theta_decisions (h : 2 ≤ P.bound) :
    Reply.Paid (ν := A.ν) (f := f) (l := l) P.decisions A.θ :=
  (Y.theta_aggregate h).mono P.aggregate_decisions

theorem allowance (hd : 2 * D.depth ≤ P.bound) (i : σ) :
    Reply.Paid (ν := A.ν) (f := f) (l := l) (step P.measured P.numbers)
      (fun o => (A.V o).allowance i) := by
  have hh : Listed P.numbers (2 * (D.depth : ℝ)) := by
    refine ⟨((2 * D.depth : ℕ) : ℚ), P.number ?_, by simp⟩
    simp only [height, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
    exact _root_.max_le hd (Nat.succ_pos _)
  apply ((Y.E i).combine (Y.L i) P.listed_one hh).congr
  intro o _
  rw [one_mul,(A.V o).allowance_eq]

end Frame.PaidTerms
end
end SFM.LiveProgress
