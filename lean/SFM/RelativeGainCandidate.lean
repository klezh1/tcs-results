module
public import SFM.RelativeGainTested

/-!
# A common set of prospective batches

A candidate contains a pilot, a time bound and a posted charge, with a
proof that every positive completion is kept and uses at most the stated
number of queries. Its outer continuation is deliberately empty. A host
can install any continuation after selection without changing the gain
or the cost. The index type need not be finite. Every finite lottery is
priced by a single witness in its support.
-/

@[expose] public section
namespace SFM.RelativeGain
open Finset Resample Movement InformationCost Prior LiveProgress
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι σ : Type} {S : List Q → Type}
    [Fintype ι] (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)
    (B : Type) [Fintype B] (s : Budget.Scale) (L : ℕ) (u : State ι Q σ)

/-- A bounded complete pilot on this node's state and paid history. -/
structure Candidate where
  plan : Plan ι Q R Y B Unit (List (Letter R B)) S
  charge : ℕ
  one : 1 ≤ charge
  cap : (charge : ℝ) ≤ s.n^2
  width : plan.length ≤ L
  legal : ∀ l : List (Letter R B), l.length = plan.length →
    (plan.finish P x u l).positive → plan.calls u l ≤ charge ∧ plan.passes u l

namespace Candidate

variable {P x B s L u} (e : Candidate P x B s L u)

/-- The selected batch may now have the required host data type. -/
def install {D : Type} (next : List (Letter R B) → State ι Q (List (Letter R B)) → D) :
    Plan ι Q R Y B D (List (Letter R B)) S :=
  ⟨e.plan.remaining,e.plan.pilot,e.plan.localState,next⟩

variable {D : Type} (next : List (Letter R B) → State ι Q (List (Letter R B)) → D)

@[simp] theorem install_length : (e.install next).length = e.plan.length := rfl

theorem install_finish (l : List (Letter R B)) :
    (e.install next).finish P x u l =
      repack (e.plan.last P x u l) (next l (e.plan.last P x u l)) := rfl

theorem install_bound (l : List (Letter R B)) (hl : l.length = (e.install next).length)
    (hp : ((e.install next).finish P x u l).positive) :
    (e.install next).calls u l ≤ e.charge ∧ (e.install next).passes u l ∧
      ((e.install next).finish P x u l).paid.length ≤ u.paid.length + e.charge := by
  obtain ⟨hc,hk⟩ := e.legal l hl hp
  exact ⟨hc,hk, ((e.install next).paid P x u l).trans_le (Nat.add_le_add_left hc _)⟩

variable [Fintype R]

/-- Measured policies embed regardless of their answer type or the
host's draw alphabet. A positive allowance can also cover a free policy. -/
def physical (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)
    (B : Type) [Fintype B] (s : Budget.Scale) (L : ℕ) (u : State ι Q σ)
    (hu : u.positive) {Z : Type} {q b : ℕ} (p : Kernels.Policy Q R Z S u.paid q b) (y : Y)
    (a : ℕ) (hc : q ≤ a) (ha : 1 ≤ a) (hb : (a : ℝ) ≤ s.n^2)
    (hl : q+b+1 ≤ L) : Candidate P x B s L u where
  plan := Physical.stage P x p u.weight y (fun _ _ _ _ => ())
  charge := a
  one := ha
  cap := hb
  width := hl
  legal l h hp := by
    have hk := Physical.stage_bound P x p u.weight y (fun _ _ _ _ => ()) hu.1 () l h hp
    exact ⟨hk.1.trans hc,hk.2.1⟩

variable {I U : Type*} {Z : U → Type*} [Fintype I] [Fintype U] [∀ j, Fintype (Z j)]
    (hu : u.positive) (X : I → ι → Bool) (W : Records ι U Z)

def tests (P : Kernels.Problem Ω Code Q A R Y S) (x : ι → Ω)
    (B : Type) [Fintype B] (s : Budget.Scale) (L : ℕ) (u : State ι Q σ)
    (hu : u.positive) (X : I → ι → Bool) (W : Records ι U Z) :
    Tests (Candidate P x B s L u) :=
  Plan.tests P x Candidate.plan Candidate.charge u.paid (u.rows hu) X W (s.p (-960000)) s.n

theorem admissible : (tests P x B s L u hu X W).admissible s :=
  fun d => ⟨d.one,d.cap⟩

theorem install_gain :
    (e.install next).gain P x u.paid (u.rows hu) X W (s.p (-960000)) s.n =
      (tests P x B s L u hu X W).gain e := rfl

theorem earns (h : (tests P x B s L u hu X W).profitable s e) :
    (s.p 64 / s.n) * (e.charge : ℝ) ≤
      (e.install next).gain P x u.paid (u.rows hu) X W (s.p (-960000)) s.n :=
  le_of_lt h

variable {Y' σ' : Type} {q b a : ℕ} (p : Kernels.Policy Q R Y' S u.paid q b) (y : Y)
    (k : Physical.Continue ι Q R B Y' σ' S)

theorem physical_gain (hc : q ≤ a) (ha : 1 ≤ a) (hb : (a : ℝ) ≤ s.n^2)
    (hl : q+b+1 ≤ L) :
    (tests P x B s L u hu X W).gain (physical P x B s L u hu p y a hc ha hb hl) =
    (Physical.stage P x p u.weight y k).gain P x u.paid (u.rows hu) X W
      (s.p (-960000)) s.n := rfl

theorem physical_tested (hc : q ≤ a) (ha : 1 ≤ a) (hb : (a : ℝ) ≤ s.n^2)
    (hl : q+b+1 ≤ L) {cap gain : ℝ} (hq : (a : ℝ) ≤ cap)
    (hg : gain ≤ (Physical.stage P x p u.weight y k).gain P x u.paid (u.rows hu) X W
      (s.p (-960000)) s.n) :
    (tests P x B s L u hu X W).tested cap gain :=
  Tests.tested_single (T := tests P x B s L u hu X W)
    (physical P x B s L u hu p y a hc ha hb hl) hq hg

end Candidate
end
end SFM.RelativeGain
