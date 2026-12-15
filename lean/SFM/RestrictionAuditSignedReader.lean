module

public import SFM.RestrictionAuditSigned
public import SFM.RestrictionAuditExteriorGrid
public import SFM.InternalPriceObserve
public import SFM.InternalPriceGain
public import SFM.FiniteMenuProjectedLaw

/-!
# A paid physical reader for signed pairs

The algorithm outputs two labels and a rational affine code. The true
coefficient is its evaluation in the analyzed row. Its numerical value
is never placed in the public experimental record.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Signed
open Finset Kernels FiniteMenu MeasuredSample PriceTransport Movement
open PolicyTrace InternalPrice.Recorded RelativeGain Prior
open scoped Classical
noncomputable section

abbrev Code (Q I : Type) := (I × I) × Form Q

def read {Q I : Type} [Fintype Q] (x : Q → ℝ) (a : Code Q I) : Reading I := (a.1,a.2.eval x)

variable {Ω Q I α : Type} [Fintype Q] {legal : (Q → ℝ) → Prop}
    {h : List Q} {q b : ℕ} {F K : Finset (Form Q)}
    {ν : SlabSlack.Law Ω} {x : Ω → {a // legal a}}
    {f : Ω → Table α} {d : PairDraw (Table α) I}

structure Reader (ν : SlabSlack.Law Ω) (x : Ω → {a // legal a}) (f : Ω → Table α)
    (h : List Q) (d : PairDraw (Table α) I) (F K : Finset (Form Q)) (q b : ℕ) where
  policy : Tree (menu K) (Code Q I) h q b
  safe : Safe (fun l z => z.2 ∈ F ∧ z.2.Supported l) policy
  payoff : ∀ o ∈ ν.support, ∀ g : Reading I → ℝ,
    Simulation.payoff (menu K) (x o).val (g ∘ read (x o).val) policy = d.payoff (f o) g

namespace Reader
variable [Fintype Ω] (A : Reader ν x f h d F K q b)

def experiment : Signed Ω I (LogPath x A.policy) where
  law := traces ((menu K).exactProblem legal) x A.policy
  ends w := w.val.answer.1
  coeff o w := w.val.answer.2.eval (x o).val

theorem agrees : A.experiment.Agrees ν f d := by
  intro o ho g
  let u := g ∘ read (I := I) (x o).val
  refine (traces_trial ((menu K).exactProblem legal) x A.policy o
    (fun z => u z.answer)).trans ?_
  exact (trial_payoff (menu K) legal (fun _ _ => True)
    (x o) A.policy u).trans (A.payoff o ho g)

theorem supports {o : Ω} {w : LogPath x A.policy}
    (hw : 0 < (A.experiment.law o).p w) :
    w.val.answer.2 ∈ F ∧ w.val.answer.2.Supported (paid x A.policy w) := by
  obtain ⟨u,_,hu⟩ := positive ((menu K).exactProblem legal) x A.policy hw
  subst w
  exact A.safe.follows (follows (MeasuredSample.experiment (menu K) legal (fun _ _ => True))
    (x o) A.policy u)

theorem disclosed {ι : Type} {d : PairDraw (Table α) (Option ι)}
    (B : Reader ν x f h d F K q b)
    (hr : ∀ o ∈ ν.support, ∀ u ∈ ν.support,
      observe K (x o).val h = observe K (x u).val h)
    {θ : Ω → ℝ} (v : Form Q) (hv : v ∈ F) (sv : v.Supported h)
    (ev : ∀ o ∈ ν.support, v.eval (x o).val = θ o) :
    B.experiment.Paid ν θ F K (fun o => (x o).val) := by
  intro o ho u hu w hw hw'
  have hs := B.supports hw
  refine ⟨paid x B.policy w,w.val.answer.2,v,hs.1,hv,hs.2,
    support_mono sv (fun _ hq => mem_addresses hq w.val.log),?_,rfl,rfl,ev o ho,ev u hu⟩
  rw [← last_reply x B.policy hw, ← last_reply x B.policy hw', hr o ho u hu]

variable {L U E B σ : Type} {Z : U → Type} [Fintype L] [Fintype U] [∀ i, Fintype (Z i)]
    [Fintype B]
    (w : Ω → ℝ) (y : Q)
    (next : Physical.Continue Ω Q (Menu.Signs ↥K) B (Code Q I) σ (menu K).Label)
    (π : Resample.Law Ω) (X : L → Ω → Bool) (D : Records Ω U Z)
    (plans : E → InformationCost.Plan Ω Q (Menu.Signs ↥K) Q B σ
      (List (Letter (Menu.Signs ↥K) B)) (menu K).Label)
    (cost : E → ℕ) (e : E) (c n : ℝ)

theorem offered (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 < π.p i → 0 < w i)
    (he : plans e = Physical.stage ((menu K).exactProblem legal) x A.policy w y next) :
    (InformationCost.Plan.tests ((menu K).exactProblem legal) x plans cost h π X D c n).tested
      (cost e) (decrease (combine π A.experiment.law) Prod.snd
        (RelativeGain.bits Prod.fst X) (pull Prod.fst D) c n) := by
  refine LiveProgress.Tests.tested_single e le_rfl ?_
  change _ ≤ (plans e).gain ((menu K).exactProblem legal) x h π X D c n
  rw [he]
  exact (physical_gain ((menu K).exactProblem legal) x A.policy w y next π X D hw hp c n).le

end Reader
end
end SFM.RestrictionAudit.Signed
