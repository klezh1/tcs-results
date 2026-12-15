module

public import SFM.InformationCostProbeSampling

/-!
# Checking drift against the saved epoch

The test at an ordinary visit compares the current and birth
distances at the representatives of the surviving labels. Identical
labels need no test. These are exactly the distances of the first
visit in the public epoch.
-/

@[expose] public section
namespace SFM.Prior.Control.Probe
open Finset Budget Movement RestrictionAudit InformationCost
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n T t : ℕ} {ι : Type} [Fintype ι] {s : Scale}
    {G : Grid s n} {C : Ground n → Type} {g : Ground n}
    {B : Type} [Fintype B] {M : FiniteMenu.Global n}
    {π : Input n ι} {u : Desk T G ι C} {b : ℕ} {E : Epoch g ι}
    {f : File s G ι C g} {D : Task T ι (File s G ι C)}

    {V : CenterUpdate.Host.Epoch s n (Index g.size) (Index n) ι}
    {U : V.Standard} {S : SetAt n} {hu : u.positive}

theorem current (b : ℕ) (ho : f.registers.frozen.Open (target π))
    (hd : Program.Drift s π (File.view G ι C) u hu f) :
    Current π hu (f.registers.frozen.epoch (target π) b ho) := by
  intro i j
  have hh : |distance (u.rows hu) (target π) (g.origin i) (g.origin j) -
      distance f.prior (target π) (g.origin i) (g.origin j)| ≤
      s.p (-4) * distance f.prior (target π) (g.origin i) (g.origin j) := by
    by_cases hij : i = j
    · subst j
      simp [RestrictionAudit.distance,prob,flag]
    · exact hd i j hij
  rw [distance_eq,distance_eq] at hh
  exact hh

theorem standard (b : ℕ) (ho : f.registers.frozen.Open (target π)) :
    (f.registers.frozen.epoch (target π) b ho).Standard :=
  ⟨rfl,rfl⟩

end
end SFM.Prior.Control.Probe
