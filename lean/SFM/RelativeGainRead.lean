module
public import SFM.RelativeGainRefreshRoute
public import SFM.RelativeGainRefreshTime
public import SFM.SlabLocalLotteryStage

/-!
# One shared outcome for a public cache purchase

The public draw chooses an entire list of addresses. The controller
retains the draw and the final signs in the proof of correctness, even
when the stored cache itself is just a unit. Every surviving row sees
the same draw and signs, so a single common certificate suffices.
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

structure Reading (ι : Type) (M : FiniteMenu.Global n) (Y : Type) (k : ℕ) (X : Type*) where
  law : SlabSlack.Law X
  draw : FiniteMenu.Lottery law k
  ask : X → List (SetAt n)
  q : ℕ
  count : ∀ z ∈ law.support, (ask z).length = q
  check : Fin k → Reply M.I → ι → Prop
  close : Fin k → Reply M.I → Y

namespace Reading
variable (D : Reading ι M (C g) k X) (r : Reply M.I)
    (b : ℕ) (E : Epoch g ι) (f : File s G ι C g) (hu : u.positive)
    (K : FilterSweep.Control.Tick (target π) s f.prior (u.rows hu) E f.store)
    (h : (f.registers.visit u.data.past.time (u.rows hu) E).Good (target π) b)


def plan : CachePlan ι (Fin k) M (C g) :=
  SlabLocal.Lottery.stage M.observation.Label D.draw D.ask D.q r ∅ D.check
    (fun i a => some (D.close i a)) none

def paid (history : List (SetAt n)) (i : Fin k) := Repair.post (D.ask (D.draw.decode i)) history

def safe (π : Input n ι) (u : Desk T G ι C) :=
  ∀ j, 0 < u.weight j → (∑ i, D.draw.law.p i *
    (if ¬D.check i (FiniteMenu.observe M.target (π.sample j).val (D.paid u.paid i)) j
      then 1 else 0)) ≤ failure n

local notation "p₀" => (D.plan r)
local notation "q₀" => (proposal p₀ b E f hu K h)
local notation "resultAt" => (Plan.finish (M.observation.exactProblem IsSubmodular) π.sample p₀ u)

include hu in
theorem completed (hr : ∀ j, 0 < u.weight j →
      r = FiniteMenu.observe M.target (π.sample j).val u.paid)
    (l : Tape M.I (Fin k)) (hl : l.length = (p₀).length) (hp : (resultAt l).positive) :
    ∃ i a, 0 < D.draw.law.p i ∧ (resultAt l).data = some (D.close i a) ∧
      (resultAt l).paid = D.paid u.paid i ∧ (p₀).calls u l = D.q ∧
      ∀ j, 0 < (resultAt l).weight j →
        a = FiniteMenu.observe M.target (π.sample j).val (resultAt l).paid ∧
        ((p₀).passes u l ↔ D.check i a j) :=
  SlabLocal.Lottery.completed (M.observation.exactProblem IsSubmodular) π.sample D.draw D.ask
    D.q r ∅ D.check (fun i a => some (D.close i a)) none D.count u hu hr l hl hp

structure Output (v : Desk T G ι C) (c : C g) (i : Fin k) (a : Reply M.I) : Prop where
  positive : 0 < D.draw.law.p i
  cache : c = D.close i a
  addresses : v.paid = D.paid u.paid i
  rows : ∀ j, 0 < v.weight j →
    a = FiniteMenu.observe M.target (π.sample j).val v.paid ∧ D.check i a j

theorem output (hr : ∀ j, 0 < u.weight j →
      r = FiniteMenu.observe M.target (π.sample j).val u.paid)
    (l : Tape M.I (Fin k)) (hl : (q₀).supports π u l) (c : C g)
    (hs : Saved p₀ b E f hu K h l c) :
    ∃ i a, D.Output (π := π) (u := u) ((q₀).finish π u l) c i a := by
  obtain ⟨i,a,hi,hc,hp,_,hw⟩ := D.completed r hu hr l hl.1 hl.2
  refine ⟨i,a,hi,Option.some.inj (hs.outcome.symm.trans hc),hp,?_⟩
  intro j hj
  exact ⟨(hw j hj).1,(hw j hj).2.mp hs.passes⟩

end Reading
end
end SFM.Prior.Control.Refresh
