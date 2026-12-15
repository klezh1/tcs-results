module

public import SFM.FiniteMenuTimed

/-!
# Calibration error on the physical table

Accuracy and activation are measured on their actual return laws.
In particular the bias guarantee is conditioned on the retained
affine calibration value, with no lower bound on its probability.
-/

@[expose] public section
namespace SFM.FiniteMenu.Global
open Parameters
open Finset Kernels MeasuredSample SampleGrid Bucket SampleGrid.Program Simulation Catalogue SignBase
open scoped Classical
noncomputable section

variable {n m : ℕ} {P : Global n} {δ : Type} [LinearOrder δ]
  {h : List (Addr n)} {s : Fin m ↪ δ} {x : Addr n → ℝ} {f : Addr m → ℝ}

def valueAt (P : Global n) (t : P.Run m h) (x : Addr n → ℝ) (g : ℝ × Mark (Fin m) → ℝ) :=
  payoff P.observation x (g ∘ atTable x) (t (observe P.target x h))

def chanceAt (P : Global n) (t : P.Run m h) (x : Addr n → ℝ) (M : ℝ) :=
  P.valueAt t x fun z => if z.1 = M then 1 else 0

def givenAt (P : Global n) (t : P.Run m h) (x : Addr n → ℝ) (M : ℝ)
    (g : Mark (Fin m) → ℝ) :=
  (P.valueAt t x fun z => if z.1 = M then g z.2 else 0) / P.chanceAt t x M

namespace Decoded
variable {t : P.Run m h} (a : P.Decoded s t x f)
include a

theorem marginal (g : ℝ → ℝ) :
    P.valueAt t x (fun z => g z.1) = Program.mean f g (calibrate (Fin m) (layers n) 16 (repeats n)) := by
  rw [valueAt, a.1]
  simp only [Bucket.pilot, Program.mean_bind, Program.mean, mean_const]

theorem conditional {M : ℝ} (hM : 0 < P.chanceAt t x M) (g : Mark (Fin m) → ℝ) :
    P.givenAt t x M g = Program.mean f g (Bucket.sample (tieRank s) (layers n) (bands n) M) := by
  rw [givenAt, div_eq_iff hM.ne', mul_comm]
  unfold chanceAt
  rw [a.marginal (fun z => if z = M then 1 else 0), valueAt, a.1]
  simp only [Bucket.pilot, Program.mean_bind, Program.mean]
  rw [← mean_right]
  apply congrArg (fun z => Program.mean f z (calibrate (Fin m) (layers n) 16 (repeats n)))
  funext u
  by_cases e : u = M
  · simp [e]
  · simp only [ite_eq_right e, zero_mul, mean_zero]

end Decoded

structure Accurate (P : Global n) (s : Fin m ↪ δ) (t : P.Run m h) (x : Addr n → ℝ)
    (f : Addr m → ℝ) : Prop where
  law : P.Decoded s t x f
  signed : EveryLeaf P.observation x
    (signedOutput (greedyOn s f univ) (layers n) (bands n) ∘ atTable x)
    (t (observe P.target x h))
  alarm : P.valueAt t x (fun z =>
      outside (benchmark s f) (Bucket.limit (layers n) (benchmark s f)) z.1) ≤ Parameters.error n
  bias : ∀ M, benchmark s f ≤ M → 0 < P.chanceAt t x M →
    (∑ i, |P.givenAt t x M (value (cap (layers n) (bands n) M) i) -
      greedyOn s f univ i|) ≤ Parameters.error n * M

theorem accuracy {t : P.Run m h} (a : P.Decoded s t x f)
    (hn : 0 < n) (hm : m ≤ n) (hf : IsSubmodular f) (he : f ∅ = 0) :
    P.Accurate s t x f := by
  have hc : Fintype.card (Fin m) ≤ n := by simpa using hm
  refine ⟨a,a.2 _ (signed_paths _ _ _ _ _ _),?_,?_⟩
  · rw [a.marginal (outside _ _), ← error_rpow]
    exact calibration_accuracy s hf he hn hc (Parameters.cover hn) (layers_pos hn) le_rfl
      (by norm_num) (repeat_fit n)
  · intro M hm' hp
    simp_rw [a.conditional hp]
    rw [← error_rpow]
    exact sampling_accuracy s hf he hn hc (Parameters.cover hn) (layers_pos hn)
      (by norm_num) (band_fit n) hm'

theorem install (P : Global n) (hn : 0 < n) (hm : m ≤ n) (s : Fin m ↪ δ)
    (ρ : RestrictionAudit.Labels (Fin n) (Fin m)) (ho : RestrictionAudit.expand ρ ∅ ∈ h) :
    ∃ t : P.timed.Run m h, P.timed.Retained t ∧
      ∀ x, IsSubmodular x → P.timed.Accurate s t x (RestrictionAudit.table ρ x) := by
  obtain ⟨t,ht,hc⟩ := P.timed_minor hn hm s ρ ho
  exact ⟨t,ht,fun x hx => accuracy (hc x hx) hn hm (RestrictionAudit.submodular ρ hx)
    (RestrictionAudit.normalized ρ x)⟩

end
end SFM.FiniteMenu.Global

