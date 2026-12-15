module

public import SFM.InformationCostBoardStarts
public import SFM.PriorOrdinaryRank
public import SFM.FilterControlFloor

/-!
# Setup obligations follow from the controller invariant

Only the unfixed representative bits need to be separated explicitly.
Validity of the permanent identifications extends the resulting floor
to every pair of original bits.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type} [Fintype ι]
    {s : Scale} {π : Input n ι} {u : Node T ι H} {g : Ground n}
    {D : Task T ι H} {t : ℕ}

namespace Task

theorem setup_stable (hu : (D.review s π).invariant s π t u) (hs : u.data.stage = .setup g) :
    stable s π u g := by
  have he := hu.1.2.2
  simpa only [review,hs] using he

theorem separation (D : Task T ι H) (s : Scale) (π : Input n ι) :
    ∀ t < T, ∀ r, (D.review s π).invariant s π t r → ∀ hr : r.positive,
    ∀ g, r.data.stage = .setup g →
      g.Separated (distance (r.rows hr) (target π)) (s.p (-32000032)) := by
  intro t _ r hi hr g hs
  exact (setup_stable hi hs).2.2 hr

theorem guarded (D : Task T ι H) (s : Scale) (π : Input n ι) (hn : s.n = (n : ℝ)) :
    Guarded (bits (target π)) s ((D.review s π).invariant s π) Sum.inl := by
  intro t _ r hi hr g hs
  have h := setup_stable hi hs
  refine ⟨fun i hp hf => h.2.1 ⟨i,(r.support hr i).mp hp,hf⟩,?_⟩
  have hv := hi.1.2.1.retained g (.inr hs)
  exact FilterSweep.Control.ordinary_floor hn hv (fun i => (r.support hr i).mp) (h.2.2 hr)

end Task

end
end SFM.Prior.Control

