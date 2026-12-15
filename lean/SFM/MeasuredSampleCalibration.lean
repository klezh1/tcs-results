module

public import SFM.MeasuredSampleMedian
public import SFM.MeasuredSamplePilot
public import SFM.BucketAbsolute

/-!
# A physical implementation of the absolute pilot

Both the calibration and the subsequent signed sample run on the same
finite menu. The returned calibration is the code of a supported affine
form. The pilot query bound holds on all branches of the policy, without
any restriction to the successful calibration event.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset SampleGrid Bucket
open scoped Classical
noncomputable section

variable {α β Z : Type} [Fintype α] [DecidableEq α]
    {h : History α} {q L : ℕ}

def Report (h : History α) (v : Table α → ℝ × Z) :=
  Measured h (fun f => (v f).1) ∧ Fixed h (fun f => (v f).2)

def report (α Z : Type) [Fintype α] : Decoder α (ℝ × Z) :=
  pair (scalar α) (discrete α Z)

theorem Builds.report_compiles {p : Table α → Program α (ℝ × Z)} (hp : Builds h q Report p) :
    Compiles h q (report α Z) (fun f g => Program.mean f g (p f)) := by
  apply hp (d := 0) (fun z _ g => g z)
  rintro l _ v ⟨⟨a, ha, hu⟩, c, hc⟩
  have hs (t : History α) (ht : l ⊆ t) (f : Table α) :
      (report α Z).paid t (a f, c) :=
    ⟨FiniteMenu.support_mono (hu f).1 (fun _ hq => ht hq), trivial⟩
  refine (Compiles.result (D := report α Z) (ha.map (fun x => (x,c))) hs).congr ?_
  exact fun f _ g => congrArg g (Prod.ext (hu f).2 (congrFun hc f).symm)

namespace Builds

theorem peak {p : Table α → ℕ → Program α ℝ} (n : ℕ)
    (hp : ∀ l, h ⊆ l → ∀ j < n, Builds l q Measured (fun f => p f j)) :
    Builds h (n*q) Measured (fun f => Bucket.peak (p f) n) := by
  induction n with
  | zero => simp only [Bucket.peak]; exact measured (Measured.zero _)
  | succ n ih =>
    simp only [Nat.succ_mul, Bucket.peak]
    apply bind (ih (fun l hl j hj => hp l hl j (Nat.lt_succ_of_lt hj)))
    intro l hl x hx
    apply bind (q' := 0) (hp l hl n (Nat.lt_succ_self _))
    exact fun _ ht _ hy => measured ((hx.mono ht).max hy)

theorem width : Builds h 4 Measured (fun _ => widthDraw α) := by
  unfold widthDraw
  apply uniform (Measured.zero _)
  intro A
  apply mass (q := 0)
  intro _ _ _ hw
  apply measured
  simpa using hw.mul_nat 4

theorem record (L R : ℕ) :
    Builds h (2048 * L ^ 2 + R * 4) Measured (fun _ => Bucket.record α L R) := by
  have hb : Builds h (L * (1024 * L * 2)) Measured (fun _ => bucketRecord α L) := by
    unfold bucketRecord
    apply peak
    exact fun _ _ _ _ => peak _ fun _ _ _ _ => bucket_trial _
  unfold Bucket.record
  rw [show 2048 * L ^ 2 = L * (1024 * L * 2) by ring]
  apply bind hb
  intro l _ B hB
  unfold widthRecord
  apply bind (q := R*4) (q' := 0) (R := Measured)
  · apply peak (q := 4)
    exact fun _ _ _ _ => width
  intro t ht w hw
  apply measured
  apply (hB.mono ht).add
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hw.mul_nat (64 * L + 2)

theorem calibrate (L R k : ℕ) :
    Builds h ((2 * k + 1) * (2048 * L ^ 2 + R * 4)) Measured
      (fun _ => Bucket.calibrate α L R k) :=
  median (p := fun _ => Bucket.record α L R) (fun _ _ => record _ _) k

variable [LinearOrder β]

theorem pilot (s : α ↪ β) (hsize : Fintype.card α ≤ 2 ^ L) (R k J : ℕ) :
    Builds h ((2*k+1) * (2048 * L^2 + R*4) + (12*L + 14 + J * (4 + 4*L)))
      Report (fun _ => Bucket.pilot s L R k J) := by
  unfold Bucket.pilot
  apply bind (calibrate _ _ _)
  intro l _ M hM
  apply bind_fixed (q' := 0) (bucket _ _ hM hsize)
  intro u hu z
  apply done
  exact ⟨hM.mono hu, z, rfl⟩

end Builds

abbrev pilotCost (L R k J : ℕ) :=
  (2*k+1) * (2048 * L^2 + R*4) + (12*L + 14 + J * (4 + 4*L))

/-- For every history there is a finite observation menu independent of
the unknown table. The policy returns a supported calibration and a sign
mark, and its decoded joint law is the law of the real-reply pilot. -/
theorem Compiles.pilot [LinearOrder β] (s : α ↪ β) (hsize : Fintype.card α ≤ 2 ^ L)
    (R k J : ℕ) :
    Compiles h (pilotCost L R k J) (report α (Mark α))
      (fun f g => Program.mean f g (Bucket.pilot s L R k J)) :=
  (Builds.pilot s hsize R k J).report_compiles

end
end SFM.MeasuredSample
