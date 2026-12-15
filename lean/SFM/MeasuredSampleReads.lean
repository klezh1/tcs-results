module

public import SFM.MeasuredSampleUniform
public import SFM.MeasuredSampleBuildsGrid
public import SFM.BucketCost

/-!
# Direct measurements for the bucket pilot

Prices, bucket sums, interval tests and incident masses are supported
expressions. The address choices in the binary search use only their
comparisons. No advice about the active row or its prices is supplied.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset SampleGrid Bucket
open scoped Classical
noncomputable section

variable {α β Z : Type} [Fintype α] [DecidableEq α]
    {h : History α} {m q : ℕ}

omit [DecidableEq α] in
theorem Measured.quarter {u : Table α → ℝ} (hu : Measured h u) :
    Measured h (fun f => u f / 4) := by
  simpa using hu.div_nat 4

omit [DecidableEq α] in
theorem Measured.twice {u : Table α → ℝ} (hu : Measured h u) :
    Measured h (fun f => 2 * u f) := by
  simpa using hu.mul_nat 2

namespace Builds

theorem measured {v : Table α → ℝ} (hv : Measured h v) :
    Builds h q Measured (fun f => .done (v f)) :=
  done hv

theorem difference (a b : Finset α) :
    Builds h 2 Measured
      (fun _ => .ask a fun x => .ask b fun y => .done (x - y)) := by
  apply ask
  apply ask
  apply measured
  exact (Measured.entry (by simp)).sub (Measured.entry (by simp))

theorem mass {R : Description α Z} (P U V : Finset α)
    {k : Table α → ℝ → Program α Z}
    (hk : ∀ l, h ⊆ l → ∀ u, Measured l u → Builds l q R (fun f => k f (u f))) :
    Builds h (q+4) R (fun f => Program.readMass P U V (k f)) := by
  unfold Program.readMass
  apply ask
  apply ask
  apply ask
  apply ask
  refine hk _ (fun {_} hq => by simp [hq]) _ ?_
  exact (((Measured.entry (by simp)).add (Measured.entry (by simp))).sub
    (Measured.entry (by simp))).sub (Measured.entry (by simp))

theorem interval (r : α ↪ ℕ) (B : α → Fin m) (k : Fin m) (l u : ℕ) :
    Builds h 2 Measured (fun _ => readInterval r B k l u) :=
  difference _ _

theorem group (B : α → Fin m) (k : Fin m) :
    Builds h 2 Measured (fun _ => groupRead B k) :=
  difference _ _

theorem bucket_trial (m : ℕ) :
    Builds h 2 Measured (fun _ => Bucket.trial α m) := by
  unfold Bucket.trial
  apply uniform (Measured.zero _)
  intro B
  apply uniform (Measured.zero _)
  intro k
  apply bind (q' := 0) (group _ _)
  exact fun _ _ _ hx => measured (hx.abs.mul_nat m)

theorem search (r : α ↪ ℕ) (B : α → Fin m) (k : Fin m) (L a : ℕ) :
    Builds h (4 * L) Fixed (fun _ => Bucket.search r B k L a) := by
  induction L generalizing a h with
  | zero => rw [Bucket.search]; exact fixed _
  | succ d ih =>
    rw [Bucket.search, show 4 * (d + 1) = 2 + (2 + 4 * d) by omega]
    apply bind (interval _ _ _ _ _)
    intro l _ x hx
    apply bind (interval _ _ _ _ _)
    intro t ht y hy
    exact branch (hy.abs.le ((hx.mono ht).abs)) (ih _) (ih _)

variable [LinearOrder β]

theorem price (s : α ↪ β) (i : α) :
    Builds h 2 Measured (fun _ => readPrice s i) :=
  difference _ _

theorem change (r : α ↪ ℕ) (s : α ↪ β) (i : α) :
    Builds h 4 Measured (fun _ => readChange r s i) := by
  unfold readChange
  apply bind (q' := 2) (price _ _)
  intro l _ v hv
  apply bind (q' := 0) (price _ _)
  exact fun _ ht _ hy => measured ((hv.mono ht).sub hy).abs

theorem incident (r : α ↪ ℕ) (s : α ↪ β) (i : α) (L : ℕ) :
    Builds h (4 * L) Measured (fun _ => readIncident r s i L) := by
  induction L with
  | zero => rw [readIncident]; exact measured (Measured.zero _)
  | succ t ih =>
    simp only [readIncident, Nat.mul_succ]
    apply bind ih
    intro l _ z hz
    apply bind (q' := 2) (price _ _)
    intro u hu a ha
    apply bind (q' := 0) (price _ _)
    intro v hv b hb
    exact measured (((hz.mono hu).mono hv).add ((ha.mono hv).sub hb).abs)

end Builds
end
end SFM.MeasuredSample
