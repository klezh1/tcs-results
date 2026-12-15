module

public import SFM.MeasuredSampleRunDecode
public import SFM.InformationCostProjection

/-!
# Information gain of a measured policy

The row and biased outcome index project to the host's actual experiment.
The projected word determines the entire physical record. In particular
posterior information and potential decrease from a subroutine are the
same on both spaces, even for early termination and zero-probability
signal outcomes.
-/

@[expose] public section
namespace SFM.MeasuredSample.Run

open Finset Kernels PolicyTrace Prior Movement Information RelativeGain InformationCost
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y Z ι B σ : Type} {S : List Q → Type}
    {h : List Q} {q b k : ℕ}

theorem log_bound {P : Problem Ω Code Q A R Z S} {x : Ω} {p : Policy Q R Z S h q b}
    {z : Trace Q R Z S} (hz : Follows P x p z) : z.log.length ≤ steps p := by
  induction hz with
  | output _ => exact Nat.zero_le _
  | query a next tail ih =>
    have he := ih.trans (steps_le _)
    simp only [Trace.prepend, List.length_cons, steps, frame]
    omega
  | signal a next u tail ih =>
    have he := ih.trans (steps_le _)
    simp only [Trace.prepend, List.length_cons, steps, frame]
    omega

def encode (k : ℕ) (l : List (Letter R B)) : Word R B k :=
  fun i => l[i.val]?.getD (.inr (.inl true))

theorem encode_list (l : List (Letter R B)) (hl : l.length = k) :
    List.ofFn (encode k l) = l := by
  apply List.ext_getElem
  · rw [List.length_ofFn, hl]
  · intro i h₁ h₂
    rw [List.getElem_ofFn]
    simp [encode, List.getElem?_eq_getElem h₂]

variable (P : Problem Ω Code Q A R Y S) (x : ι → Ω) (valid : Code → Z → Prop)
    (p : Policy Q R Z S h q b)

def record (u : ι × Bits b) : Trace Q R Z S :=
  execute (withAnswer P valid) (x u.1) p u.2

def emit (k : ℕ) (u : ι × Bits b) : Point ι R B k :=
  (u.1, encode k (word k (record P x valid p u).log))

theorem emit_list (hk : steps p ≤ k) (u : ι × Bits b) :
    List.ofFn (emit (B := B) P x valid p k u).2 =
      word k (record P x valid p u).log :=
  encode_list _ (word_length ((log_bound (follows _ _ p _)).trans hk))

theorem emit_iff (hk : steps p ≤ k) (u v : ι × Bits b) :
    (emit (B := B) P x valid p k u).2 = (emit P x valid p k v).2 ↔
      record P x valid p u = record P x valid p v := by
  constructor
  · intro he
    have he' := congrArg List.ofFn he
    rw [emit_list _ _ _ _ hk, emit_list _ _ _ _ hk] at he'
    exact word_inj (follows _ _ _ _) (follows _ _ _ _) he'
  · intro he
    simp only [emit, he]

variable [Fintype ι] (ν : Resample.Law ι)

/-- Outcome coordinates have their actual table-dependent weights. -/
def indexLaw : Resample.Law (ι × Bits b) where
  p u := ν.p u.1 * weight (withAnswer P valid) (x u.1) p u.2
  nonneg u := mul_nonneg (ν.nonneg _) (weight_nonneg _ _ _ _)
  total := by
    simp only [Fintype.sum_prod_type, ← mul_sum, weight_total, mul_one, ν.total]

theorem indexLaw_mean (g : ι → Trace Q R Z S → ℝ) :
    Movement.avg (indexLaw P x valid p ν) (fun u => g u.1 (record P x valid p u)) =
      ∑ i, ν.p i * (trial (withAnswer P valid) (x i) p).mean (g i) := by
  simp only [Movement.avg, indexLaw, record, Fintype.sum_prod_type, Law.mean, trial,
    mul_sum, mul_assoc]

theorem indexLaw_rows : Projects ν (indexLaw P x valid p ν) Prod.fst := by
  intro f
  simp only [Movement.avg, indexLaw, Fintype.sum_prod_type, ← sum_mul, ← mul_sum,
    weight_total, mul_one]

variable [Fintype R] [Fintype B]
    {F : Rule ι Q R Y B σ S} {put : ℕ → Frame Q R Z S → σ}

theorem trialLaw_mean (F : Rule ι Q R Y B σ S) (s : State ι Q σ)
    (k : ℕ) (g : ι → Statistic Q R B σ) :
    Movement.avg (trialLaw P x (F.machine P x) s s.paid ν k)
      (fun u => replay P x F s (List.ofFn u.2) (g u.1)) =
      ∑ i, ν.p i * batch P x F s k i (g i) := by
  simp only [Movement.avg, trialLaw, Point, Fintype.sum_prod_type, replay, batch, mul_sum, mul_assoc]

/-- The row distribution can be different from the weights stored in
the rule's launch state, provided positive rows remain positive there. -/
theorem Executes.trialLaw (hf : Executes F put) (hk : steps p ≤ k) (l : List (Step Q R S))
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∀ j, 0 < ν.p j → 0 < w j)
    (g : ι → Statistic Q R B σ) :
    let s := launch put k l p w
    Movement.avg (InformationCost.trialLaw P x (F.machine P x) s h ν k)
      (fun u => replay P x F s (List.ofFn u.2) (g u.1)) =
    Movement.avg (indexLaw P x valid p ν)
      (fun u => terminal put k l h (g u.1) (record P x valid p u)) := by
  dsimp only
  refine (trialLaw_mean P x ν F (launch put k l p w) k g).trans ?_
  rw [indexLaw_mean P x valid p ν (fun i => terminal put k l h (g i))]
  apply sum_congr rfl
  intro i _
  rcases (ν.nonneg i).eq_or_lt with hi | hi
  · rw [← hi, zero_mul, zero_mul]
  rw [hf.block P x valid k l p hk w hw i (hs i hi)]

theorem Executes.projects (hf : Executes F put) (hk : steps p ≤ k) (l : List (Step Q R S))
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∀ j, 0 < ν.p j → 0 < w j) :
    Projects (InformationCost.trialLaw P x (F.machine P x) (launch put k l p w) h ν k)
      (indexLaw P x valid p ν) (emit P x valid p k) := by
  intro f
  have he := hf.trialLaw P x valid p ν hk l w hw hs
    (fun i r _ _ _ _ => f (i, encode k r))
  have he' (u : Word R B k) : encode k (List.ofFn u) = u :=
    List.ofFn_injective (encode_list _ List.length_ofFn)
  simpa only [terminal, replay, emit, he'] using! he.symm

/-- This gives equality of the gain for the selected experiment and
the gain computed from the complete physical trace. -/
theorem Executes.decrease {L U : Type} {C : U → Type}
    [Fintype L] [Fintype U] [∀ a, Fintype (C a)]
    (hf : Executes F put) (hk : steps p ≤ k) (l : List (Step Q R S))
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∀ j, 0 < ν.p j → 0 < w j)
    (X : L → ι → Bool) (D : Records ι U C) (a n : ℝ) :
    RelativeGain.decrease
      (InformationCost.trialLaw P x (F.machine P x) (launch put k l p w) h ν k)
      Prod.snd (bits Prod.fst X) (pull Prod.fst D) a n =
    RelativeGain.decrease (indexLaw P x valid p ν) (record P x valid p)
      (bits Prod.fst X) (pull Prod.fst D) a n := by
  exact ((hf.projects P x valid p ν hk l w hw hs).decrease_eq
    (bits Prod.fst X) (pull Prod.fst D) a n Prod.snd (record P x valid p)
    (fun u v _ _ => (emit_iff P x valid p hk u v).symm)).symm

end
end SFM.MeasuredSample.Run
