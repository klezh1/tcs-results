module
public import SFM.RelativeGainRead
public import SFM.SlabLocalLottery

/-!
# Fixed-length lottery instruments supply a refresh route

The only time input is the measured call bound. Disclosed draws and
the terminal guard cost two additional positions. The callback sees
the same draw and final reply on all rows of this successful word.
-/

@[expose] public section
namespace SFM.Prior.Control.Refresh
open Finset Budget RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} [Fintype ι]
    {s : Scale} {G : Grid s n} {C : Ground n → Type}
    {A : Task T ι (File s G ι C)} {π : Input n ι} {M : FiniteMenu.Global n}
    {u : Desk T G ι C} {g : Ground n}
    {k : ℕ} {X : Type*}

namespace Reading
variable (D : Reading ι M (C g) k X) (r : Reply M.I)
    (b : ℕ) (E : Epoch g ι) (f : File s G ι C g) (hu : u.positive)
    (K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store)
    (h : (f.registers.visit u.data.past.time (u.rows hu) E).Good (target π) b)

local notation "p₀" => (D.plan r)
local notation "q₀" => (proposal p₀ b E f hu K h)
local notation "resultAt" => (Plan.finish (M.observation.exactProblem IsSubmodular) π.sample p₀ u)

theorem offer (ho : f.registers.frozen.Open (target π))
    (hr : ∀ j, 0 < u.weight j → r = FiniteMenu.observe M.target (π.sample j).val u.paid)
    (hsafe : D.safe π u)
    (hq : (D.q:ℝ) ≤ fee π b u.data.past.time (u.rows hu) E f + reserved f) :
    Offer (π := π) p₀ b E f hu := by
  refine ⟨width π b _ _ E f ho hq,?_,?_,?_⟩
  · exact SlabLocal.Lottery.rejection_le (M.observation.exactProblem IsSubmodular) π.sample
      D.draw D.ask D.q r ∅ D.check (fun i a => some (D.close i a)) none D.count u hu hr hsafe
  · intro l hl hp
    obtain ⟨_,_,_,_,_,hc,_⟩ := D.completed r hu hr l hl hp
    rwa [hc]
  · intro l hl hp _
    obtain ⟨i,a,_,hc,_⟩ := D.completed r hu hr l hl hp
    exact ⟨D.close i a,hc⟩

theorem route
    (hc : Legal s π u) (hs : u.data.stage = .work g b E f)
    (ht : ¬ (countdown s (A.review s π).hn (A.review s π).rank).done u)
    (hm : Remembered u) (huR : Uniform (M.observation.exactProblem IsSubmodular) π.sample u)
    (hd : f.registers.Ready (target π) b u.data.past.time)
    (hw : (u.paid.length : ℝ) + reserved f ≤ posted u)
    (ha : active π b u.data.past.time (u.rows hu) E f)
    (hr : ∀ j, 0 < u.weight j → r = FiniteMenu.observe M.target (π.sample j).val u.paid)
    (hsafe : D.safe π u)
    (hq : (D.q:ℝ) ≤ fee π b u.data.past.time (u.rows hu) E f + reserved f)
    (hstop : ¬ K.continues) (hdrift : Program.Drift s π (File.view G ι C) u hu f)
    (handle : ∀ l c i a, Saved p₀ b E f hu K h l c →
      D.Output (π := π) (u := u) ((q₀).finish π u l) c i a →
        A.record ((q₀).finish π u l)) :
    Route A π M.target u hu q₀ := by
  have ho := D.offer r b E f hu hd.opened hr hsafe hq
  refine ⟨⟨admissible p₀ b E f hu K h ht ho,?_⟩,
    counts p₀ b E f hu K h hs ho,restarts p₀ b E f hu K h ho,
    graph p₀ b E f hu K h hs ho hstop,?_,fun _ h => False.elim h⟩
  · intro l hl
    apply accepted p₀ b E f hu K h l hc hs ht hm huR hd hw ha ho hl
    intro c hv
    obtain ⟨i,a,hout⟩ := D.output r b E f hu K h hr l hl c hv
    exact handle l c i a hv hout
  · intro _ _ _ _ _ he
    cases hs.symm.trans he
    exact hdrift

end Reading
end
end SFM.Prior.Control.Refresh
