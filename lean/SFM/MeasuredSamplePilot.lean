module

public import SFM.MeasuredSampleProposal

/-!
# The signed absolute-price draw at a measured calibration

Every branch, including the failure outcome, is implemented on the
same finite sign menu for all inputs. The signed label comes from a
comparison. The real multiplier is never used as an oracle reply.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset SampleGrid Bucket
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α]
    {h : History α} {b M u : Table α → ℝ} {L : ℕ}

theorem Measured.cap (hM : Measured h M) (L J : ℕ) :
    Measured h (fun f => Bucket.cap L J (M f)) := by
  have he : (fun f => Bucket.cap L J (M f)) =
      fun f => (↑(512 * L * J ^ 2 : ℕ) : ℝ) * M f := by
    funext f
    rw [Bucket.cap, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [he]
  exact hM.mul_nat _

theorem Measured.level (hM : Measured h M) (j : ℕ) :
    Measured h (fun f => Bucket.level (M f) j) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Bucket.level] using hM.div_nat (2^j)

theorem Measured.multiplier (hu : Measured h u) (J m k : ℕ) :
    Measured h (fun f => Bucket.multiplier J m k * u f) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Bucket.multiplier] using hu.mul_nat (2 * J * m * k)

namespace Builds

variable [DecidableEq α]

theorem coin (i : α) (J m k : ℕ) (hC : Measured h M) (hy : Measured h u) :
    Builds h 0 Fixed (fun f => Bucket.coin i (M f) (Bucket.multiplier J m k) (u f)) := by
  have hw := hy.abs.multiplier J m k
  unfold Bucket.coin
  apply branch (hw.le hC)
  · apply ratio hw hC
    · exact of_public (((Measured.zero h).lt hy).map
        (fun e => some (i, decide e)))
    · exact fixed _
  · exact fixed _

theorem corrected (r : α ↪ ℕ) (L m J : ℕ) (hb : Measured h b)
    (hM : Measured h M) (i : α) (hy : Measured h u) :
    Builds h (J * (4 + 4 * L)) Fixed
      (fun f => Bucket.corrected r L m J (b f) (M f) i (u f)) := by
  unfold Bucket.corrected
  apply bind_fixed (q' := 0) (countTests (fun l hl => retry r L m (hb.mono hl) i) J)
  intro l hl k
  exact coin i J m k ((hM.mono hl).cap L J) (hy.mono hl)

theorem finish (r : α ↪ ℕ) (L m J : ℕ) (hb : Measured h b)
    (hM : Measured h M) (o : Option α) :
    Builds h (2 + J * (4 + 4 * L)) Fixed (fun f => Bucket.finish r L m J (b f) (M f) o) := by
  cases o with
  | none => exact fixed _
  | some i =>
    simp only [Bucket.finish]
    apply bind (price _ _)
    intro l hl y hy
    have hb' := hb.mono hl
    have ht := (hb'.lt hy.abs).map₂ (hy.abs.le hb'.twice) And
    exact branch ht (corrected r L m J hb' (hM.mono hl) i hy) (fixed _)

theorem oneScale (r : α ↪ ℕ) (m J : ℕ) (hb : Measured h b)
    (hM : Measured h M) (hL : Fintype.card α ≤ 2 ^ L) :
    Builds h (12 * L + 14 + J * (4 + 4 * L)) Fixed
      (fun f => Bucket.oneScale r L m J (b f) (M f)) := by
  unfold Bucket.oneScale
  rw [show 12 * L + 14 + J * (4 + 4 * L) =
    12 * L + 12 + (2 + J * (4 + 4 * L)) by omega]
  exact bind_fixed (proposal r m hb hM hL)
    (fun _ hl o => finish r L m J (hb.mono hl) (hM.mono hl) o)

/-- Signed output at public scales with an affine measured calibration.
The number of table queries is identical to the real-reply bound. -/
theorem bucket (r : α ↪ ℕ) (J : ℕ) (hM : Measured h M)
    (hL : Fintype.card α ≤ 2 ^ L) :
    Builds h (12 * L + 14 + J * (4 + 4 * L)) Fixed
      (fun f => Bucket.sample r L J (M f)) := by
  unfold Bucket.sample
  apply branch ((Measured.zero _).lt hM)
  · apply uniform_fixed
    intro j
    exact oneScale r _ J (hM.level _) hM hL
  · exact fixed _

end Builds
end
end SFM.MeasuredSample
