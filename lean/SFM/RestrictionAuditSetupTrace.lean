module

public import SFM.RestrictionAuditSetupReader
public import SFM.InternalPriceObserve

/-!
# Physical calibration tests

Use an indicator of a charge mismatch to export the exact numerical
charge on every positive branch. The ticket's payment certificate
also holds on branches of probability zero. In particular, guarding
the output by both correctness and charge equality costs only the
original probability of a calibration error.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Setup.Offer.Reader
open Finset Kernels FiniteMenu MeasuredSample PriceTransport Movement
open PolicyTrace InternalPrice.Recorded
open scoped Classical
noncomputable section

variable {α Y Q Ω : Type} [Fintype Q] {A : Offer α Y} {q b : ℕ}
    {φ : Finset α → Q} {o : Option Q} {F K : Finset (Form Q)}
    {ν : SlabSlack.Law Ω} {legal : (Q → ℝ) → Prop} {x : Ω → {a // legal a}}
    {paid : List Q} (D : A.Reader ν x φ o paid F K q b)

theorem safe_trace {i : Ω} {w : Trace Q (Menu.Signs ↥K) (Y × Form Q) (menu K).Label}
    (hw : Follows (withAnswer ((menu K).exactProblem legal) (fun _ _ => True))
      (x i) D.policy w) : A.paidAt φ o F (addresses paid w.log) w.answer :=
  D.safe.follows hw

theorem supports (w : LogPath x D.policy) : A.paidAt φ o F
    (addresses paid w.val.log) w.val.answer := by
  obtain ⟨⟨i,u⟩,hu⟩ := w.property
  rw [← hu]
  exact D.safe.follows (follows (MeasuredSample.experiment (menu K) legal (fun _ _ => True))
    (x i) D.policy u)

theorem exact_law {i : Ω} (hi : i ∈ ν.support) (g : Y × ℝ → ℝ) :
    (trial (withAnswer ((menu K).exactProblem legal) (fun _ _ => True))
      (x i) D.policy).mean (fun w => g (read (x i).val w.answer)) =
      A.joint (localTable φ o (x i).val) g :=
  (trial_payoff (menu K) legal (fun _ _ => True)
    (x i) D.policy (g ∘ read (x i).val)).trans (D.payoff i hi g)

def Valid (A : Offer α Y) (φ : Finset α → Q) (o : Option Q) (x : Ω → {a // legal a})
    (good : Ω → Y → Prop) (i : Ω) (z : Y × Form Q) :=
  good i z.1 ∧ z.2.eval (x i).val = A.charge z.1 (localTable φ o (x i).val)

theorem failure {i : Ω} (hi : i ∈ ν.support) (good : Ω → Y → Prop) :
    (trial (withAnswer ((menu K).exactProblem legal) (fun _ _ => True))
      (x i) D.policy).mean (fun w => if Valid A φ o x good i w.answer then 0 else 1) =
      A.result (localTable φ o (x i).val) (miss (good i)) := by
  let f := localTable φ o (x i).val
  let g : Y × ℝ → ℝ := fun z =>
    @ite ℝ (good i z.1 ∧ z.2 = A.charge z.1 f) (Classical.propDecidable _) 0 1
  refine (D.exact_law hi g).trans (congrArg (A.result f) ?_)
  funext y
  by_cases hy : good i y <;> simp [g,f,miss,hy]

variable [Fintype Ω]

theorem expectation {i : Ω} (hi : i ∈ ν.support) (g : Y × ℝ → ℝ) :
    avg (traces ((menu K).exactProblem legal) x D.policy i)
      (fun w => g (read (x i).val w.val.answer)) =
      A.joint (localTable φ o (x i).val) g :=
  (traces_trial ((menu K).exactProblem legal) x D.policy i
    (fun w => g (read (x i).val w.answer))).trans (D.exact_law hi g)

theorem cap {i : Ω} (hi : i ∈ ν.support) {w : LogPath x D.policy}
    (hw : 0 < (traces ((menu K).exactProblem legal) x D.policy i).p w) :
    w.val.answer.2.eval (x i).val = A.charge w.val.answer.1 (localTable φ o (x i).val) := by
  let f := localTable φ o (x i).val
  let g : Y × ℝ → ℝ := fun z => if z.2 = A.charge z.1 f then 0 else 1
  have he := D.expectation hi g
  have hz : A.joint f g = 0 := by
    have hn : A.result f (fun _ => 0) = 0 :=
      (D.payoff i hi (fun _ => 0)).symm.trans (PriceTransport.payoff_const _ _ 0 _)
    simpa only [Offer.joint,g,ite_true] using hn
  by_contra hh
  have hp : 0 < avg (traces ((menu K).exactProblem legal) x D.policy i)
      (fun u => g (read (x i).val u.val.answer)) := by
    apply sum_pos'
    · intro j _
      exact mul_nonneg ((traces ((menu K).exactProblem legal) x D.policy i).nonneg j)
        (by simp only [g]; split <;> norm_num)
    · exact ⟨w,mem_univ _,by simpa [g,f,read,hh] using hw⟩
  exact hp.ne' (he.trans hz)

end
end SFM.RestrictionAudit.Setup.Offer.Reader
