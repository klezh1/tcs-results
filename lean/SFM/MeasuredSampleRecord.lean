module

public import SFM.MeasuredSampleMinor
public import SFM.MeasuredSampleAbsolute

/-!
# Separate setup and fresh draws

The setup pays for a single common offset and one calibration. The
returned code can later be reused at no charge. A fresh draw does not
rebuild the record. Truncation to zero on negative codes makes the
magnitude valid even on histories incompatible with the present table.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels FiniteMenu Bucket SampleGrid.Program
open scoped Classical
noncomputable section

abbrev setupCost (L R k : ℕ) := (2*k+1) * (2048 * L^2 + R*4) + 1

abbrev sampleCost (L J : ℕ) := 12*L + 14 + J * (4 + 4*L)

abbrev Record (β : Type) := Form (Finset β)

variable {α β δ : Type} [Fintype α] [Fintype β]
    (φ : Finset β → Finset α) (o : Option (Finset α)) (c : Record β)
    {h : History α}

def saved (f : Table α) := max 0 (c.eval (localTable φ o f))

theorem saved_nonneg (f : Table α) : 0 ≤ saved φ o c f := le_max_left _ _

def allowance (L J : ℕ) (f : Table α) := Bucket.cap L J (saved φ o c f)

theorem allowance_nonneg (L J : ℕ) (f : Table α) : 0 ≤ allowance φ o c L J f := by
  unfold allowance Bucket.cap
  exact mul_nonneg (by positivity) (saved_nonneg _ _ _ _)

variable {φ o c}

theorem Ready.saved (hc : Ready φ o h c) : Measured h (MeasuredSample.saved φ o c) :=
  (Measured.zero _).max hc.measured

theorem Ready.allowance (hc : Ready φ o h c) (L J : ℕ) :
    Measured h (MeasuredSample.allowance φ o c L J) := by
  have he : ((512 * L * J^2 : ℕ) : ℝ) = 512 * (L : ℝ) * (J : ℝ)^2 := by push_cast; ring
  have hu := hc.saved.mul_nat (512 * L * J^2)
  rw [he] at hu
  exact hu

variable [DecidableEq α] [DecidableEq β] [LinearOrder δ]
    {f : Table α} {n L J R k : ℕ} {C : ℝ}

def setup (φ : Finset β → Finset α) (L R k : ℕ) : Goal α ℝ :=
  fun f g => mean (localTable φ (some (φ ∅)) f) g (Bucket.calibrate β L R k)

theorem setup_paid (φ : Finset β → Finset α)
    (hs : ∀ f, IsSubmodular f → IsSubmodular (localTable φ (some (φ ∅)) f))
    (L R k : ℕ) :
    Compiles h (setupCost L R k) (within φ (some (φ ∅)) (scalar β)) (setup φ L R k) := by
  apply Compiles.ask (φ ∅)
  exact (Builds.calibrate (h := []) L R k).measured_compiles.within
    ⟨by simp, offset_paid List.mem_cons_self⟩ hs

omit [DecidableEq α] in
theorem setup_accuracy (s : β ↪ δ) (hf : IsSubmodular (localTable φ (some (φ ∅)) f))
    (hn : 0 < n) (hN : Fintype.card β ≤ n) (hsize : n < 2 ^ L) (hL : 0 < L)
    (hR : 16 ≤ R) (hC : 0 < C) (hk : (L : ℝ) * C ≤ k) :
    let b := benchmark s (localTable φ (some (φ ∅)) f)
    setup φ L R k f (outside b (limit L b)) ≤ (n : ℝ)^(-C) :=
  calibration_accuracy s hf (by simp) hn hN hsize hL hR hC hk

def fresh (φ : Finset β → Finset α) (o : Option (Finset α)) (c : Record β)
    (s : β ↪ δ) (L J : ℕ) : Goal α (Mark β) :=
  fun f g => mean (localTable φ o f) g (Bucket.sample (tieRank s) L J (saved φ o c f))

theorem Ready.fresh (hc : Ready φ o h c)
    (hs : ∀ f, IsSubmodular f → IsSubmodular (localTable φ o f))
    (s : β ↪ δ) (J : ℕ) (hsize : Fintype.card β ≤ 2 ^ L) :
    Compiles h (sampleCost L J) (discrete α (Mark β)) (MeasuredSample.fresh φ o c s L J) := by
  obtain ⟨l,hp,hsupp⟩ := hc
  have hu : Measured l (fun x => max 0 (c.eval x)) :=
    (Measured.zero l).max (Measured.form hsupp)
  exact (Builds.bucket (tieRank s) J hu hsize).fixed_compiles.project_discrete hp hs

omit [DecidableEq α] in
theorem fresh_accuracy (s : β ↪ δ) (hf : IsSubmodular (localTable φ o f))
    (he : localTable φ o f ∅ = 0) (hn : 0 < n) (hN : Fintype.card β ≤ n)
    (hsize : n < 2 ^ L) (hL : 0 < L) (hC : 0 < C) (hJ : (L : ℝ) * (C + 1) ≤ J)
    (hM : benchmark s (localTable φ o f) ≤ saved φ o c f) :
    (∑ i, |fresh φ o c s L J f (Bucket.value (allowance φ o c L J f) i) -
      SignBase.greedyOn s (localTable φ o f) univ i|) ≤ (n : ℝ)^(-C) * saved φ o c f :=
  sampling_accuracy s hf he hn hN hsize hL hC hJ hM

end
end SFM.MeasuredSample
