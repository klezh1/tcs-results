module

public import SFM.MeasuredSampleTimedCalibration
public import SFM.MeasuredSampleRecord
public import SFM.FiniteMenuLeaves

/-!
# Calibration records from a single finite local strategy

The law here returns the actual affine record, including its local
coefficients. Reading its nonnegative part has exactly the calibrated
scalar distribution for every submodular input.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Calib
open Finset Kernels FiniteMenu FiniteMenu.Simulation MeasuredSample SampleGrid
open scoped Classical
noncomputable section

variable (β : Type) [Fintype β] [DecidableEq β] (L R k : ℕ)

abbrev calls (L R k : ℕ) := (2*k+1) * (2048 * L^2 + R*4)

structure Plan where
  F : MeasuredSample.Forms β
  strategy : Strategy F (scalar β) [] (calls L R k) (calibBits (Fintype.card β) L R k)
  safe : ∀ r, Safe (scalar β).paid (strategy r)
  law : ∀ f, IsSubmodular f → ∀ g : ℝ → ℝ,
    payoff (menu F) f (fun c => g ((scalar β).eval f c)) (strategy (observe F f [])) =
      Program.mean f g (Bucket.calibrate β L R k)

def plan : Plan β L R k :=
  Classical.choice (show Nonempty (Plan β L R k) from by
    obtain ⟨F,hF⟩ := (TimedBuilds.calibrate (h := ([] : History β)) L R k).measured_compiles
    obtain ⟨p,hs,hp⟩ := hF F (Subset.refl _) [] (List.Subset.refl _)
    exact ⟨⟨F,p,hs,hp⟩⟩)

def stock : Finset (Record β) :=
  replyForms (fun c : (scalar β).Code => c) (plan β L R k).strategy

def run : Goal β (Record β) :=
  let a := plan β L R k
  fun f g => payoff (menu a.F) f g (a.strategy (observe a.F f []))

private theorem truncate {α : Type} (f : Table α) (g : ℝ → ℝ) (p : Program α ℝ)
    (hp : Bucket.Every f (fun x => 0 ≤ x) p) :
    Program.mean f (fun x => g (max 0 x)) p = Program.mean f g p := by
  induction p with
  | done x => exact congrArg g (max_eq_right hp)
  | ask _ _ ih => exact ih _ hp
  | toss _ _ _ _ il ir => rw [Program.mean,Program.mean,il hp.1,ir hp.2]

theorem read {f : Table β} (hf : IsSubmodular f) (g : ℝ → ℝ) :
    run β L R k f (fun c => g (max 0 (c.eval f))) =
      Program.mean f g (Bucket.calibrate β L R k) :=
  ((plan β L R k).law f hf (fun x => g (max 0 x))).trans
    (truncate f g _ (Bucket.calibrate_nonneg f L R k))

end
end SFM.RestrictionAudit.Calib
