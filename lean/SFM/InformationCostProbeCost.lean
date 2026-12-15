module

public import SFM.InformationCostBoardForecast
public import SFM.RelativeGainNode

/-!
# Posting an exact minimum probe

The physical observation is the deterministic finite-menu plan,
including all comparisons it makes. Its query allowance and total
letter length fit the same budgets as every other candidate.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost FilterTail FiniteMenu
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type} [Fintype ι]
    {s : Scale} {π : Input n ι} {u : Node T ι H} {g : Ground n}
    {G : Global n} {hu : u.positive}
    {E : CenterUpdate.Host.Epoch s n (Index g.size) (Index n) ι}

namespace Probe

theorem charge (s : Scale) : 1 ≤ probeCost (slabSize s) :=
  Nat.succ_le_succ (Nat.zero_le _)

theorem cost (s : Scale) : (probeCost (slabSize s) : ℝ) ≤ s.n := by
  rw [← s.unit]
  exact (probe_upper s).trans ((mul_le_mul_of_nonneg_right (by norm_num : (16:ℝ) ≤ 32)
    (s.nn _)).trans (s.step_le (by decide)))

theorem cap (s : Scale) : (probeCost (slabSize s) : ℝ) ≤ s.n ^ 2 :=
  (cost s).trans (by
    rw [sq]
    exact le_mul_of_one_le_right (zero_le_one.trans s.one_le) s.one_le)

theorem time (hn : s.n = (n : ℝ)) (hn' : 2 ≤ n) :
    probeCost (slabSize s) + 0 + 1 ≤ n ^ 50 := by
  have hc := cost s
  rw [hn] at hc
  have h : probeCost (slabSize s) ≤ n := by exact_mod_cast hc
  exact le_trans (by nlinarith : probeCost (slabSize s) + 0 + 1 ≤ n ^ 2)
    (Nat.pow_le_pow_right (by omega) (by decide))

def trial (G : Global n) (π : Input n ι) (B : Type) [Fintype B]
    (hu : u.positive) (U : E.Standard) (S : SetAt n)
    (hf : Local.family (Fin n) (Fin (slabSize s)) ⊆ G.target) (k : E.initial.Survivor) :
    TrialAt G π.sample B s u :=
  RelativeGain.Candidate.physical (G.observation.exactProblem IsSubmodular) π.sample B s
    (n^50) u hu (asPolicy u.paid (planned (labels U) S hf k)) ∅
    (probeCost (slabSize s)) le_rfl (charge s) (cap s) (time E.scale E.hn)

theorem trial_cost (G : Global n) (π : Input n ι) (B : Type) [Fintype B]
    (hu : u.positive) (U : E.Standard) (S : SetAt n)
    (hf : Local.family (Fin n) (Fin (slabSize s)) ⊆ G.target) (k : E.initial.Survivor) :
    (trial G π B hu U S hf k).charge = probeCost (slabSize s) := rfl

end Probe

end
end SFM.Prior.Control
