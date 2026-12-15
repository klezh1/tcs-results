module
public import SFM.RelativeGainCandidate
public import SFM.RelativeGainSparse
public import SFM.PriorBoard

/-!
# Selecting a batch at the current controller node

Both the candidate gain and its subsequent accounting use precisely
the inclusive memory at the node. The admissibility bounds are supplied
by the candidate type. No estimate on the cardinality of the prior, the
set of candidates or the answer types of probes enters this argument.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset InformationCost RestrictionAudit LiveProgress RelativeGain
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι] {H : Ground n → Type}
    (M : FiniteMenu.Global n) (x : ι → {f : SetAt n → ℝ // IsSubmodular f})
    (B : Type) [Fintype B] (s : Budget.Scale) (u : Node T ι H)

abbrev TrialAt := Candidate (M.observation.exactProblem IsSubmodular) x B s (n^50) u

def labelsAt := RestrictionAudit.bits (fun a => designated (x a).val)

def testsAt (hu : u.positive) :=
  Candidate.tests (M.observation.exactProblem IsSubmodular) x B s (n^50) u hu
    (labelsAt x) ((source T ι H).words (labelsAt x) s n T u)

theorem tests_admissible (hu : u.positive) : (testsAt M x B s u hu).admissible s :=
  Candidate.admissible hu _ _

variable {M x B s u}

theorem trial_earns (hu : u.positive) (e : TrialAt M x B s u)
    (he : (testsAt M x B s u hu).profitable s e)
    (next : List (Letter (Kernels.Menu.Signs M.I) B) →
      State ι (SetAt n) (List (Letter (Kernels.Menu.Signs M.I) B)) → Board T ι H) :
    (s.p 64 / s.n) * (e.charge : ℝ) ≤
      (e.install next).gain (M.observation.exactProblem IsSubmodular) x u.paid (u.rows hu)
        (labelsAt x) ((source T ι H).words (labelsAt x) s n T u) (s.p (-960000)) s.n :=
  e.earns next hu _ _ he

variable (M x B s u) (hu : u.positive)
    {g : Ground n} (E : Epoch g ι) (ha : E.admitted (u.rows hu) s)
    {α σ β : Type} [Fintype α] [Fintype σ] [DecidableEq α] [LinearOrder β]
    {D : Slab.Layout (Fin E.restriction.size) α σ}
    {r : Fin E.restriction.size ↪ β} {t : Slab.Scale α}
    (C : Site.Reached (supported (u.rows hu) E.keep (E.retained_pos _ s ha))
      (fun a => (x a).val) M.target u.paid E.restriction D)
    (V : C.site.Measurements r t)

theorem live_decision
    (hp : Reply.Paid (ν := V.frame.ν) (f := fun a => (x a).val)
      (l := u.paid) M.target V.frame.θ)
    (data : ∀ h : V.frame.Positive, V.frame.Data s (testsAt M x B s u hu) h) :
    (C.site.incumbent ∈ u.paid ∧
      ∀ a, 0 < u.weight a → E.keep a → IsMinimizer (x a).val C.site.incumbent) ∨
      ∃ e : TrialAt M x B s u, (testsAt M x B s u hu).profitable s e := by
  rcases V.decision hp (tests_admissible M x B s u hu) data with ⟨hm,h⟩ | ⟨e,_,_,he⟩
  · left
    refine ⟨hm, fun a h₁ h₂ => h a ?_⟩
    exact (mem_supported _ _ _ _).mpr ⟨h₂,(u.support hu a).mpr h₁⟩
  · exact Or.inr ⟨e,he⟩

end
end SFM.Prior.Control
