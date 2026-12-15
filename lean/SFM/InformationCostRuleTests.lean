module

public import SFM.InformationCostRule

/-!
# The test charge from finite-prior row computations

At a launch the rule has its current posterior and the list of letters
already observed. The gain uses only this posterior, the record words of
its possible rows and the proposed experiment. The time used for
registering graph updates in the proof does not enter the machine.
-/

@[expose] public section
namespace SFM.InformationCost
open Finset Budget Resample Movement Information RelativeGain Prior
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ L ε : Type} {S : List Q → Type}
    [Fintype ι] [Fintype B] [Fintype R] [Fintype L]
    (P : Kernels.Problem Ω Code Q A R Y S) (F : Rule ι Q R Y B σ S)
    (π : Kernels.Law Ω ι) (z : σ)
    (X : L → ι → Bool) (E : ℕ → List (Letter R B) → ι → Prop)
    (s : Scale) (n T : ℕ) (b : ℝ)

/-- Relative to the frozen launch records, the word of the chosen batch
is the entire transcript, including any registered independent choices. -/
def gainAt (l : List (Letter R B)) (h : (F.read P π z l).positive) (k : ℕ) : ℝ :=
  decrease (nextLaw P F π z l h k) Prod.snd (bits Prod.fst X)
    (pull Prod.fst (prefixRecords P F π z X E s n T l)) b s.n

variable (erase : ε → Point ι R B T → Option ℕ) {C k : ℕ}

theorem gain_eq (hr : rowRemoval P F π z E T erase)
    (u : Stop (ruleHistory P F π z T)) (a : Point ι R B T)
    (ha : 0 < (ruleHistory P F π z T).μ.p a) (hk : u.time a + k ≤ T) :
    decrease (startLaw u ha) (fun w => segment hk w.2) (bits Prod.fst X)
      (records (bits Prod.fst X) s n T erase u) b s.n =
    gainAt P F π z X E s n T b ((List.ofFn a.2).take (u.time a))
      (F.read_positive P π z a ((Nat.le_add_right _ _).trans hk) ha) k := by
  let l := (List.ofFn a.2).take (u.time a)
  let proj := fun x : Point ι R B T => (x.1, segment hk x.2)
  let D := pull (Prod.fst : Point ι R B k → ι) (prefixRecords P F π z X E s n T l)
  have ht : u.time a ≤ T := (Nat.le_add_right _ _).trans hk
  have hp := trial_projection P (F.machine P π.sample) π (State.initial π z) u a ha hk
  have hs (j : Levels n) (x : Point ι R B T) (hx : 0 < (startLaw u ha).p x) :
      (records (bits Prod.fst X) s n T erase u).record j x = (pull proj D).record j x :=
    frozen_rule P F π z X E s n T erase hr u a ht j x hx
  refine (decrease_agree (D := records (bits Prod.fst X) s n T erase u)
    (E := pull proj D) _ b s.n (startLaw u ha) _ rfl hs).trans ?_
  rw [gainAt, nextLaw_eq P F π z T a ht ha k]
  exact hp.decrease_eq (bits Prod.fst X) D b s.n Prod.snd
    (fun w => segment hk w.2) (fun _ _ _ _ => Iff.rfl)

/-- The right side uses one rejection count per epoch. The experiment
gain is evaluated from finite prior rows at the launch, including the
entire last batch. -/
theorem rule_tests_le [Fintype ε] (bounds : Bounds s L n C (horizon L T))
    (hr : rowRemoval P F π z E T erase) (hb : 0 < b)
    (W : Batches (ruleHistory P F π z T) T) (Q' : Fin T → Point ι R B T → ℝ)
    (profit : ∀ i a, ∀ ha : 0 < (ruleHistory P F π z T).μ.p a, 0 < Q' i a →
      (s.p 64 / s.n) * Q' i a ≤
        gainAt P F π z X E s n T b ((List.ofFn a.2).take i.val)
          (F.read_positive P π z a i.isLt.le ha) (W.len i a)) :
    avg (ruleHistory P F π z T).μ (fun a => ∑ i, Q' i a) ≤
      s.p 1 * s.p 31999936 * (s.p 32000000 +
        s.p 31360000 * Journal.erasureMass (ruleHistory P F π z T) erase) := by
  refine tests_from_history (bits Prod.fst X) s n T erase bounds _ _ W.intervals hb Q' ?_
  intro i a ha hq
  let u := launch (ruleHistory P F π z T) i
  have hk : u.time a + W.len i a ≤ T := W.enough i a
  refine ⟨Word R B (W.len i a), fun x => segment hk x.2,
    segment_same P (F.machine P π.sample) π (State.initial π z) u (W.finish i)
      a hk (W.finish_at i a), ?_⟩
  exact (profit i a ha hq).trans_eq
    (gain_eq P F π z X E s n T b erase hr u a ha hk).symm

end
end SFM.InformationCost
