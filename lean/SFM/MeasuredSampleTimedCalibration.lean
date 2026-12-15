module

public import SFM.MeasuredSampleTimedReads
public import SFM.MeasuredSampleAbsolute

/-!
# Time bounds for the absolute pilot

Each raw calibration block is a maximum over fixed public trial
counts. The median repeats whole blocks, and the final draw uses
the already paid calibration. The ordered stock provides one menu
for every reference order together with both explicit bounds.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset SampleGrid Bucket
open scoped Classical
noncomputable section

variable {α β Z : Type} [Fintype α] [DecidableEq α]
    {h : History α} {q b L : ℕ}

theorem TimedBuilds.report_compiles {p : Table α → Program α (ℝ × Z)} (hp : TimedBuilds h q b Report p) :
    Timed h q b (report α Z) (fun f g => Program.mean f g (p f)) := by
  apply hp (d := 0) (m := 0) (fun z _ g => g z)
  rintro l _ v ⟨⟨a, ha, hu⟩, c, hc⟩
  have hs (t : History α) (ht : l ⊆ t) (f : Table α) :
      (report α Z).paid t (a f, c) :=
    ⟨FiniteMenu.support_mono (hu f).1 (fun _ hq => ht hq), trivial⟩
  refine (Timed.result (D := report α Z) (ha.map (fun x => (x,c))) hs).congr ?_
  exact fun f _ g => congrArg g (Prod.ext (hu f).2 (congrFun hc f).symm)

namespace TimedBuilds

theorem draws (hp : ∀ l, h ⊆ l → TimedBuilds l q b Measured p) (n : ℕ) :
    TimedBuilds h (n*q) (n*b) Vector (fun f => Bucket.draws (p f) n) := by
  induction n generalizing h with
  | zero =>
    simp only [Bucket.draws]
    apply done
    exact fun i => Fin.elim0 i
  | succ n ih =>
    simp only [Nat.succ_mul, Nat.add_comm (n*q) q, Nat.add_comm (n*b) b, Bucket.draws]
    apply bind (hp _ (List.Subset.refl _))
    intro l hl x hx
    apply bind (q' := 0) (b' := 0) (ih (h := l) (fun a ha => hp a (fun {_} hq => ha (hl hq))))
    intro a ha v hv
    apply done
    intro i
    cases i using Fin.cases with
    | zero => simpa using hx.mono ha
    | succ i => simpa using hv i

theorem median (hp : ∀ l, h ⊆ l → TimedBuilds l q b Measured p) (k : ℕ) :
    TimedBuilds h ((2*k+1)*q) ((2*k+1)*b) Measured (fun f => medianOf (p f) k) := by
  unfold medianOf
  apply bind (q' := 0) (b' := 0) (draws hp _)
  exact fun _ _ _ hx => done (Measured.median hx)

theorem peak {p : Table α → ℕ → Program α ℝ} (n : ℕ)
    (hp : ∀ l, h ⊆ l → ∀ j < n, TimedBuilds l q b Measured (fun f => p f j)) :
    TimedBuilds h (n*q) (n*b) Measured (fun f => Bucket.peak (p f) n) := by
  induction n with
  | zero => simp only [Bucket.peak]; exact measured (Measured.zero _)
  | succ n ih =>
    simp only [Nat.succ_mul, Bucket.peak]
    apply bind (ih (fun l hl j hj => hp l hl j (Nat.lt_succ_of_lt hj)))
    intro l hl x hx
    apply bind (q' := 0) (b' := 0) (hp l hl n (Nat.lt_succ_self _))
    exact fun _ ht _ hy => measured ((hx.mono ht).max hy)

theorem width : TimedBuilds h 4 (0+Fintype.card α) Measured (fun _ => widthDraw α) := by
  unfold widthDraw
  apply uniform BitsBound.subset (Measured.zero _)
  intro A
  apply mass (q := 0)
  intro _ _ _ hw
  apply measured
  simpa using hw.mul_nat 4

abbrev blockBits (N L R : ℕ) := L * (1024*L * trialBits N (7+L+L)) + R*(0+N)

theorem record (L R : ℕ) :
    TimedBuilds h (2048 * L ^ 2 + R * 4) (blockBits (Fintype.card α) L R) Measured (fun _ => Bucket.record α L R) := by
  have hb : TimedBuilds h (L * (1024 * L * 2))
      (L * (1024*L * trialBits (Fintype.card α) (7+L+L))) Measured (fun _ => bucketRecord α L) := by
    unfold bucketRecord
    apply peak
    exact fun _ _ _ hj => peak _ fun _ _ _ _ => bucket_trial (BitsBound.bucket L hj.le)
  unfold Bucket.record
  rw [show 2048 * L ^ 2 = L * (1024 * L * 2) by ring]
  apply bind hb
  intro l _ B hB
  unfold widthRecord
  apply bind (q := R*4) (q' := 0) (b' := 0) (R := Measured)
  · apply peak (q := 4)
    exact fun _ _ _ _ => width
  intro t ht w hw
  apply measured
  apply (hB.mono ht).add
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hw.mul_nat (64 * L + 2)

theorem calibrate (L R k : ℕ) :
    TimedBuilds h ((2 * k + 1) * (2048 * L ^ 2 + R * 4))
      (calibBits (Fintype.card α) L R k) Measured
      (fun _ => Bucket.calibrate α L R k) :=
  median (p := fun _ => Bucket.record α L R) (fun _ _ => record _ _) k

variable [LinearOrder β]

theorem pilot (s : α ↪ β) (hsize : Fintype.card α ≤ 2 ^ L) (R k J : ℕ) :
    TimedBuilds h ((2*k+1) * (2048 * L^2 + R*4) + (12*L + 14 + J * (4 + 4*L)))
      (pilotBits (Fintype.card α) L R k J) Report (fun _ => Bucket.pilot s L R k J) := by
  unfold Bucket.pilot
  apply bind (calibrate _ _ _)
  intro l _ M hM
  apply bind_fixed (q' := 0) (b' := 0) (bucket _ _ hM hsize)
  intro u hu z
  apply done
  exact ⟨hM.mono hu, z, rfl⟩

end TimedBuilds

/-- For every history there is a finite observation menu independent of
the unknown table. The policy returns a supported calibration and a sign
mark, and its decoded joint law is the law of the real-reply pilot. -/
theorem Timed.pilot [LinearOrder β] (s : α ↪ β) (hsize : Fintype.card α ≤ 2 ^ L)
    (R k J : ℕ) :
    Timed h (pilotCost L R k J) (pilotBits (Fintype.card α) L R k J) (report α (Mark α))
      (fun f g => Program.mean f g (Bucket.pilot s L R k J)) :=
  (TimedBuilds.pilot s hsize R k J).report_compiles


namespace Pilot

theorem bounded_cover (α : Type) [Fintype α] [DecidableEq α] (L R k J : ℕ) :
    ∃ F : Forms α, Covers α L R k J (F, pilotBits (Fintype.card α) L R k J) := by
  by_cases hsize : Fintype.card α ≤ 2^L
  · obtain ⟨F,hF⟩ := Timed.family
      (v := fun s : Order α => fun f g => Program.mean f g (Bucket.pilot s L R k J))
      (fun s => Timed.pilot (h := []) s hsize R k J)
    exact ⟨F, fun _ => hF⟩
  · exact ⟨∅, fun h => False.elim (hsize h)⟩

def timedStock (α : Type) [Fintype α] [DecidableEq α] (L R k J : ℕ) :=
  Guard.forms (bounded_cover α L R k J).choose

variable {δ : Type} [LinearOrder δ] {R k J : ℕ}

theorem timed_available (s : α ↪ δ) (hsize : Fintype.card α ≤ 2^L)
    {G : Forms α} (hG : timedStock α L R k J ⊆ G) (l : History α) :
    ∃ a : Strategy G (report α (Mark α)) l (pilotCost L R k J)
        (pilotBits (Fintype.card α) L R k J), Law a s L R k J := by
  unfold Law
  rw [← pilot_order s]
  exact ((bounded_cover α L R k J).choose_spec hsize (order s)).realizes G hG l (List.nil_subset _)

end Pilot
end
end SFM.MeasuredSample
