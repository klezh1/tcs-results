module

public import SFM.MeasuredSampleTimedBuilds
public import SFM.MeasuredSampleBuildsGrid

/-!
# Grid draws with both physical budgets
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Interleave
open scoped Classical
noncomputable section

variable {α ι Z : Type} [Fintype α] [DecidableEq α]
    {h : History α} {q b : ℕ}

theorem TimedBuilds.of_policy {p : Table α → SampleGrid.Program α Z}
    (hp : Timed h q b (discrete α Z) (fun f g => SampleGrid.Program.mean f g (p f))) :
    TimedBuilds h q b Fixed p := by
  intro β D d m K hk
  exact hp.continue_fixed (k := K) (fun l hl z => hk l hl _ ⟨z,rfl⟩)

/-- The cell sampler can be placed in front of any measured stage. -/
theorem TimedBuilds.grid [Fintype ι] (A : ι → Finset α) (P : Finset α) {u v : List ι}
    (hd : Disjoint (cover A u) (cover A v)) :
    TimedBuilds h (4 * SampleGrid.depth u v + 4) (SampleGrid.depth u v) Fixed
      (fun _ => SampleGrid.sample A P u v) := by
  apply TimedBuilds.of_policy
  refine ⟨rectForms α, fun G hG l _ =>
    ⟨fun _ => sample A hG P u v l, ?_, fun f hf g => sample_eq A hG g hf P hd l⟩⟩
  exact fun _ => Safe.discrete _

end
end SFM.MeasuredSample

