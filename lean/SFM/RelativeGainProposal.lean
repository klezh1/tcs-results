module
public import SFM.RelativeGainNode
public import SFM.PriorBoardReview

/-!
# Profitable batches as admissible controller proposals

The gain is evaluated with the old memory. Selecting a continuation
updates the public board but changes neither the word likelihood nor
the number of queries charged.
-/

@[expose] public section
namespace SFM.Prior.Control.Proposal
open Finset InformationCost RestrictionAudit RelativeGain
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι B : Type} [Fintype ι] [Fintype B] {H : Ground n → Type}
    {M : FiniteMenu.Global n} {π : Input n ι} {s : Budget.Scale} {u : Node T ι H}
    {A : Review T ι H}

theorem supported_last {I J : Type} {N : Kernels.Menu (SetAt n) I J}
    (π : Input n ι) (u : Node T ι H) (hu : u.positive)
    (p : Batch T ι B H N) (l : Tape I B)
    {i : ι} (hi : 0 < (p.last (N.exactProblem IsSubmodular) π.sample u l).weight i) :
    (p.finish (N.exactProblem IsSubmodular) π.sample u l).positive := by
  let v := p.last (N.exactProblem IsSubmodular) π.sample u l
  have hv (j : ι) : 0 ≤ v.weight j :=
    mul_nonneg (hu.1 j) (p.pilot.likelihood_nonneg _ _ _ _ _ _)
  exact ⟨hv,sum_pos' (fun j _ => hv j) ⟨i,mem_univ _,hi⟩⟩

variable (e : TrialAt M π.sample B s u)
    (next : Tape M.I B → State ι (SetAt n) (Tape M.I B) → Board T ι H)
    (mark sweep : Prop)

def testing : Proposal T ι B H M.observation where
  plan := e.install next
  test := e.charge
  marking := mark
  sweeping := sweep

private abbrev publicReplies (I : Type) [Fintype I] : Fintype (Reply I) := inferInstance

private theorem earn_if {I J : Type} [Fintype I] [fr : Fintype (Reply I)] {N : Kernels.Menu (SetAt n) I J}
    (π : Input n ι) (s : Budget.Scale) (u : Node T ι H) (hu : u.positive)
    (a : Proposal T ι B H N) (w : Candidate (N.exactProblem IsSubmodular) π.sample B s (n^50) u)
    (f : Tape I B → State ι (SetAt n) (Tape I B) → Board T ι H)
    (hp : a.plan = w.install f) (ht : a.test = (w.charge : ℝ))
    (he : (Candidate.tests (N.exactProblem IsSubmodular) π.sample B s (n^50) u hu
      (labelsAt π.sample) ((source T ι H).words (labelsAt π.sample) s n T u)).profitable s w) :
    s.p 64 / s.n * a.test ≤ a.gain π s u hu := by
  cases (Subsingleton.elim (publicReplies I) fr)
  unfold gain
  rw [hp,ht,show RestrictionAudit.bits (target π) = labelsAt π.sample from rfl]
  exact w.earns f hu _ _ he

theorem testing_admissible (hu : u.positive)
    (hlive : ¬ (countdown s A.hn A.rank).done u)
    (he : (testsAt M π.sample B s u hu).profitable s e) :
    Admissible A s π u hu (testing e next mark sweep) := by
  refine ⟨e.width,fun h => (hlive h).elim,fun h => False.elim h,?_,?_,?_⟩
  · have ha : ∀ i l, ¬ (testing e next mark sweep).alarm i l := fun _ _ h => h
    simp only [risk,Movement.avg,Movement.flag,ite_eq_right (ha _ _),mul_zero,sum_const_zero]
    unfold failure
    exact div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) _)
  · intro l hl i hi _ _ _
    exact (e.install_bound next l hl
      (supported_last (N := M.observation) π u hu (e.install next) l hi)).2.1
  · intro _
    exact earn_if (N := M.observation) π s u hu (testing e next mark sweep) e next rfl rfl he

end
end SFM.Prior.Control.Proposal
