module
public import SFM.RelativeGainPlan
public import SFM.MeasuredSampleRunProjection

/-!
# Physical policies as menu plans

The pilot runs the measured policy, revealing each supported sign record
and each actual draw. When the policy finishes early, the remaining
positions are deterministic successful checks. The plan keeps the actual
address history and can hand arbitrary public data to the next phase.
-/

@[expose] public section
namespace SFM.RelativeGain.Physical
open Finset Resample Movement InformationCost Prior MeasuredSample MeasuredSample.Run
open PolicyTrace
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y Z ι B σ τ D : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] (P : Kernels.Problem Ω Code Q A R Y S)
    (x : ι → Ω) {h : List Q} {q b : ℕ} (p : Kernels.Policy Q R Z S h q b)
    (F : Rule ι Q R Y B σ S) (put : ℕ → Frame Q R Z S → σ)
    (w : ι → ℝ) (k : ℕ)
    (close : List (Letter R B) → State ι Q (State ι Q σ) → τ)

def pilot : InformationCost.Plan ι Q R Y B τ (State ι Q σ) S :=
  ⟨k, F.machine P x, launch put (k+1) [] p w, close⟩

def read (peek : σ → D) (v : Word R B (k+1)) : D :=
  let M := F.machine P x
  peek (M.finish (launch put (k+1) [] p w) h (List.ofFn v)).1.data

/-- Read out any finite field of the completed log and answer. -/
def project (fallback : D) (g : Trace Q R Z S → D) : Frame Q R Z S → D
  | ⟨_, _, _, .output z, l⟩ => g ⟨l, z⟩
  | ⟨_, _, _, .query _ _, _⟩ => fallback
  | ⟨_, _, _, .signal _ _, _⟩ => fallback

theorem project_done (fallback : D) (g : Trace Q R Z S → D) (l : List Q)
    (a : Trace Q R Z S) : project fallback g (done l a) = g a := rfl

variable [Fintype R] {F put}

theorem payoff (hf : Executes F put) (valid : Code → Z → Prop)
    (hk : steps p ≤ k+1) (hw : ∀ i, 0 ≤ w i) {i : ι} (hi : 0 < w i)
    (peek : σ → D) (g : Trace Q R Z S → D)
    (hpeek : ∀ l z, peek (put 0 (done l z)) = g z) (f : D → ℝ) :
    avg ((pilot P x p F put w k close).wordLaw P x h i)
      (fun v => f (read P x p F put w k peek v)) =
    (trial (withAnswer P valid) (x i) p).mean (fun z => f (g z)) := by
  let stat : Statistic Q R B σ := fun _ a _ _ _ => f (peek a)
  have e := hf.block P x valid (k+1) [] p hk w hw i hi stat
  have he : terminal put (k+1) [] h stat = fun z => f (g z) := by
    funext z
    simp only [stat, terminal, List.nil_append, hpeek]
  rw [he] at e
  exact e

end
end SFM.RelativeGain.Physical
