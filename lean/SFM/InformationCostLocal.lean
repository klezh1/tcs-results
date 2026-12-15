module

public import SFM.InformationCostArchive

/-!
# Local proof rule for the total test budget

A host may select a plan from its current data without referring to
the host itself. It suffices to prove that its posted test price buys
the prospective gain and that the complete plan fits and preserves its
state invariant. Erasures are counted once per epoch by construction.
-/

@[expose] public section
namespace SFM.InformationCost.Source
open Finset Prior Budget Movement Information
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ ε L : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] [Fintype R] [Fintype L] [Fintype ε]
    (D : Source ι Q σ ε) (P : Kernels.Problem Ω Code Q A R Y S)
    (M : Macro ι Q R Y B σ τ S) (π : Kernels.Law Ω ι) (z : σ)
    (X : L → ι → Bool) (s : Scale) (n T : ℕ) (b : ℝ)
    (price : State ι Q σ → ℝ) (I : ℕ → State ι Q σ → Prop) {C : ℕ}

def profitable : Prop :=
  ∀ t, t < T → ∀ r : State ι Q σ, I t r → ∀ hr : r.positive, 0 < price r →
    (s.p 64 / s.n) * price r ≤
      (M.offer r hr).gain P π.sample r.paid (r.rows hr) X (D.words X s n T r) b s.n

theorem tests_le (bounds : Bounds s L n C (horizon L T)) (hb : 0 < b)
    (hs : D.stores P π.sample M z) (initial : I 0 (State.initial π z))
    (h : M.maintains P π.sample False I T)
    (profit : D.profitable P M π X s n T b price I) :
    avg (M.history P π z T).μ (M.total P π z T price) ≤
      s.p 1 * s.p 31999936 * (s.p 32000000 +
        s.p 31360000 * Journal.erasureMass (M.history P π z T) (D.log P M π z).erase) := by
  refine M.tests_le P π z X (D.log P M π z).fresh s n T b price _ I
    bounds ((D.log P M π z).row_removal _ _ _ _ _) hb initial h ?_
  intro l hl r he hi hr hq
  rw [← D.agree P M π z hs X s n T l r he hr]
  exact profit l.length hl r hi hr hq

/-- A generic write operation implements storage. The gain premise
concerns only the unwrapped plan, before the bookkeeping continuation
is attached. -/
theorem wrap_tests_le (bounds : Bounds s L n C (horizon L T)) (hb : 0 < b)
    (write : σ → Memory ι ε → σ) (hw : ∀ d m, D.past (write d m) = m)
    (hz : (D.past z).time = 0) (initial : I 0 (State.initial π z))
    (h : (D.wrap P π.sample M write).maintains P π.sample False I T)
    (profit : D.profitable P M π X s n T b price I) :
    let F := D.wrap P π.sample M write
    avg (F.history P π z T).μ (F.total P π z T price) ≤
      s.p 1 * s.p 31999936 * (s.p 32000000 +
        s.p 31360000 * Journal.erasureMass (F.history P π z T) (D.log P F π z).erase) :=
  D.tests_le P (D.wrap P π.sample M write) π z X s n T b price I bounds hb
    (D.wrap_stores P π.sample M write hw z hz) initial h profit

end
end SFM.InformationCost.Source
