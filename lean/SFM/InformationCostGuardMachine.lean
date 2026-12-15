module
public import SFM.RelativeGainExecution
public import SFM.RelativeGainUniversal
public import SFM.PriorBatchClean

/-!
# A terminal check for an adaptive measured experiment

The first q+a letters execute the physical policy with at most q
queries and a signals. A final virtual check accepts a row exactly
when the observed answer is valid for that row. No information about
that check is needed to compute the output of the physical policy.
-/

@[expose] public section
namespace SFM.InformationCost.Guarded
open Finset Kernels Prior PolicyTrace MeasuredSample MeasuredSample.Run
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y Z ι D : Type} {S : List Q → Type}
    [Fintype ι] (B : Type) [Fintype B] (y : Y) (ok : ι → Z → Prop)
    (P : Problem Ω Code Q A R Y S) (x : ι → Ω)
    {h : List Q} {q a : ℕ} (p : Policy Q R Z S h q a) (w : ι → ℝ)

abbrev Register (Q R Z : Type) (S : List Q → Type) := ℕ × Frame Q R Z S

def payload (z : Register Q R Z S) : Option Z :=
  RelativeGain.Physical.project none (fun t => some t.answer) z.2

def accepts (z : Register Q R Z S) (i : ι) := ∃ v, payload z = some v ∧ ok i v

omit [Fintype ι] in
theorem accepts_done (h : List Q) (z : Trace Q R Z S) (i : ι) :
    accepts ok (0,done h z) i ↔ ok i z.answer := by
  change (∃ v, some z.answer = some v ∧ ok i v) ↔ _
  simp

def control (Q R : Type) (S : List Q → Type) : Rule ι Q R Y B (Register Q R Z S) S where
  decide v hv := if v.data.1 = 0 then
    ⟨.check (fun i => decide (accepts ok v.data i)),fun _ => v.data⟩
    else (Run.rule (fun _ => y)).decide v hv
  result _ := y

local notation "F₀" => control B y ok Q R S

theorem executes : Executes F₀ Prod.mk := by
  intro h q a t l p w hs
  dsimp only [control]
  rw [ite_eq_right (show (launch Prod.mk (t+1) l p w).data.1 ≠ 0 from Nat.succ_ne_zero t)]
  exact rule_executes (ι := ι) (B := B) (fun _ => y) t l p w hs

theorem zero (v : State ι Q (Register Q R Z S)) (hv : v.positive) (ht : v.data.1 = 0) :
    (F₀).step v = ⟨.check (fun i => decide (accepts ok v.data i)), fun _ => v.data⟩ := by
  rw [Rule.step,dite_eq_left hv]
  exact ite_eq_left ht

abbrev start (p : Policy Q R Z S h q a) (w : ι → ℝ) : State ι Q (Register Q R Z S) :=
  launch Prod.mk (q+a) [] p w

abbrev motor := (F₀).machine P x

def pilot (save : Z → D) :
    Plan ι Q R Y B (Option D) (State ι Q (Register Q R Z S)) S :=
  ⟨q+a,motor B y ok P x,start p w,fun _ v => (payload v.data.data).map save⟩

def plan (save : Z → D) : Plan ι Q R Y B (Option D) (List (Letter R B)) S :=
  (pilot B y ok P x p w save).universal

theorem length (save : Z → D) : (plan B y ok P x p w save).length = q+a+1 := rfl

theorem sum_last [Fintype R] {k : ℕ} (f : List (Letter R B) → ℝ) :
    (∑ u : Word R B (k+1), f (List.ofFn u)) =
      ∑ u : Word R B k, ∑ e : Letter R B, f (List.ofFn u ++ [e]) := by
  induction k generalizing f with
  | zero =>
    rw [sum_words]
    simp [Word]
  | succ k ih =>
    rw [sum_words, sum_words (fun l => ∑ e : Letter R B, f (l ++ [e]))]
    refine sum_congr rfl fun e _ => ?_
    exact ih (fun l => f (e :: l))

end
end SFM.InformationCost.Guarded
