module

public import SFM.InformationCostEmulation
public import SFM.InformationCostSchedule
public import SFM.InformationCostRuleTests

/-!
# Expected cost of the plans selected by a host

Only the local pilot has to demonstrate a gain. Its continuation or the
decision to run a later test never enters the gain. The charge is issued
once at the initial boundary, including the last complete batch.
-/

@[expose] public section
namespace SFM.InformationCost.Macro
open Finset Prior Budget Resample Movement Information RelativeGain
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ τ L ε : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] [Fintype R] [Fintype L]
    (P : Kernels.Problem Ω Code Q A R Y S) (M : Macro ι Q R Y B σ τ S)
    (π : Kernels.Law Ω ι) (z : σ)
    (X : L → ι → Bool) (E : ℕ → List (Letter R B) → ι → Prop)
    (s : Scale) (n T : ℕ) (b : ℝ)

abbrev history :=
  ruleHistory P (M.rule P π.sample) π (.ready z) T

abbrev archive (l : List (Letter R B)) :=
  prefixRecords P (M.rule P π.sample) π (.ready z) X E s n T l

theorem local_gain (l : List (Letter R B)) (r : State ι Q σ)
    (hr : M.here P π z l = start r) (h : r.positive) :
    gainAt P (M.rule P π.sample) π (.ready z) X E s n T b l
      (show (M.here P π z l).positive by rw [hr]; exact h) (M.offer r h).length =
      (M.offer r h).gain P π.sample r.paid (r.rows h) X (M.archive P π z X E s n T l) b s.n := by
  have ht : nextLaw P (M.rule P π.sample) π (.ready z) l
      (show (M.here P π z l).positive by rw [hr]; exact h) (M.offer r h).length =
      trialLaw P π.sample (M.offer r h).pilot (M.offer r h).localState
        r.paid (r.rows h) (M.offer r h).length := by
    have hr' : (M.here P π z l).rows (by rw [hr]; exact h) = r.rows h := by
      unfold State.rows
      congr 1
      funext i
      simp only [State.mass, hr]
      rfl
    unfold nextLaw
    dsimp only
    unfold here at hr hr'
    rw [hr', hr]
    exact M.trial P π.sample (start r) h
  unfold gainAt
  rw [ht]
  rfl

variable (price : State ι Q σ → ℝ)

/-- A busy tick is already paid. -/
def charge (u : State ι Q (Mode ι Q R Y B σ τ S)) : ℝ :=
  match u.data with
  | .ready d => price (repack u d)
  | .busy _ => 0

omit [Fintype ι] [Fintype R] in
theorem boundary {u : State ι Q (Mode ι Q R Y B σ τ S)}
    (hq : 0 < charge price u) : ∃ r, u = start r ∧ 0 < price r := by
  rcases u with ⟨d,b,w⟩
  cases d with
  | ready a => exact ⟨⟨a,b,w⟩,rfl,hq⟩
  | busy p => exact False.elim (lt_irrefl 0 hq)

def total (a : Point ι R B T) : ℝ :=
  ∑ i : Fin T, charge price (M.node P π z T i a)

variable [Fintype ε] {C : ℕ} (erase : ε → Point ι R B T → Option ℕ)
    (I : ℕ → State ι Q σ → Prop)

/-- The only gain premise concerns the actual plan proposed at a positive
public boundary. No estimated cost or success probability is used to
form the posterior. -/
theorem tests_le (bounds : Bounds s L n C (horizon L T))
    (hr : rowRemoval P (M.rule P π.sample) π (.ready z) E T erase) (hb : 0 < b)
    (initial : I 0 (State.initial π z)) (h : M.maintains P π.sample False I T)
    (profit : ∀ l : List (Letter R B), l.length < T → ∀ r : State ι Q σ,
      M.here P π z l = start r → I l.length r → ∀ hp : r.positive, 0 < price r →
      (s.p 64 / s.n) * price r ≤
        (M.offer r hp).gain P π.sample r.paid (r.rows hp) X (M.archive P π z X E s n T l) b s.n) :
    avg (M.history P π z T).μ (M.total P π z T price) ≤
      s.p 1 * s.p 31999936 * (s.p 32000000 +
        s.p 31360000 * Journal.erasureMass (M.history P π z T) erase) := by
  refine rule_tests_le P (M.rule P π.sample) π (.ready z) X E s n T b erase bounds hr hb
    (M.batches P π z T)
    (fun i a => charge price (M.node P π z T i a)) ?_
  intro i a ha hq
  obtain ⟨r,he,hq'⟩ := boundary price hq
  let l := (List.ofFn a.2).take i.val
  have ht : l.length = i.val := by simp [l, i.isLt.le]
  have hp : (M.here P π z l).positive :=
    (M.rule P π.sample).read_positive P π (.ready z) a i.isLt.le ha
  have hi := M.invariant P False I π z initial h l (ht.le.trans i.isLt.le) hp (fun h => h.elim)
  change M.here P π z l = start r at he
  change certified P π.sample False I T l.length (M.here P π z l) at hi
  rw [he] at hp hi
  have hh := profit l (ht.trans_lt i.isLt) r he hi hp hq'
  have hg := M.local_gain P π z X E s n T b l r he hp
  rw [M.length_eq P π z I initial h i a ha]
  change M.node P π z T i a = start r at he
  rw [he, M.slot_start r hp]
  exact hh.trans_eq hg.symm

end
end SFM.InformationCost.Macro
