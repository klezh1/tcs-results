module

public import SFM.MeasuredSampleTimedUniform
public import SFM.MeasuredSampleTimedBuildsGrid
public import SFM.MeasuredSamplePilot
public import SFM.MeasuredSampleBitCount

/-!
# Quantitative costs of elementary bucket reads
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset SampleGrid Bucket Interleave
open scoped Classical
noncomputable section

def trialBits (N d : ℕ) := 0 + d + N*d

variable {α β Z : Type} [Fintype α] [DecidableEq α]
    {h : History α} {m q e : ℕ}

namespace TimedBuilds

theorem measured {v : Table α → ℝ} (hv : Measured h v) :
    TimedBuilds h q e Measured (fun f => .done (v f)) :=
  done hv

theorem difference (a b : Finset α) :
    TimedBuilds h 2 0 Measured
      (fun _ => .ask a fun x => .ask b fun y => .done (x - y)) := by
  apply ask
  apply ask
  apply measured
  exact (Measured.entry (by simp)).sub (Measured.entry (by simp))

theorem mass {R : Description α Z} (P U V : Finset α)
    {k : Table α → ℝ → Program α Z}
    (hk : ∀ l, h ⊆ l → ∀ u, Measured l u → TimedBuilds l q e R (fun f => k f (u f))) :
    TimedBuilds h (q+4) e R (fun f => Program.readMass P U V (k f)) := by
  unfold Program.readMass
  apply ask
  apply ask
  apply ask
  apply ask
  refine hk _ (fun {_} hq => by simp [hq]) _ ?_
  exact (((Measured.entry (by simp)).add (Measured.entry (by simp))).sub
    (Measured.entry (by simp))).sub (Measured.entry (by simp))

theorem interval (r : α ↪ ℕ) (B : α → Fin m) (k : Fin m) (l u : ℕ) :
    TimedBuilds h 2 0 Measured (fun _ => readInterval r B k l u) :=
  difference _ _

theorem group (B : α → Fin m) (k : Fin m) :
    TimedBuilds h 2 0 Measured (fun _ => groupRead B k) :=
  difference _ _

theorem bucket_trial {m d : ℕ} (hm : m ≤ 2^d) :
    TimedBuilds h 2 (trialBits (Fintype.card α) d) Measured (fun _ => Bucket.trial α m) := by
  unfold Bucket.trial
  apply uniform (BitsBound.assignment α hm) (Measured.zero _)
  intro B
  apply uniform (BitsBound.finite hm) (Measured.zero _)
  intro k
  apply bind (b' := 0) (q' := 0) (group _ _)
  exact fun _ _ _ hx => measured (hx.abs.mul_nat m)

theorem search (r : α ↪ ℕ) (B : α → Fin m) (k : Fin m) (L a : ℕ) :
    TimedBuilds h (4 * L) 0 Fixed (fun _ => Bucket.search r B k L a) := by
  induction L generalizing a h with
  | zero => rw [Bucket.search]; exact fixed _
  | succ d ih =>
    rw [Bucket.search, show 4 * (d + 1) = 2 + (2 + 4 * d) by omega]
    apply bind (b' := 0) (interval _ _ _ _ _)
    intro l _ x hx
    apply bind (b' := 0) (interval _ _ _ _ _)
    intro t ht y hy
    exact branch (hy.abs.le ((hx.mono ht).abs)) (ih _) (ih _)

variable [LinearOrder β]

theorem price (s : α ↪ β) (i : α) :
    TimedBuilds h 2 0 Measured (fun _ => readPrice s i) :=
  difference _ _

theorem change (r : α ↪ ℕ) (s : α ↪ β) (i : α) :
    TimedBuilds h 4 0 Measured (fun _ => readChange r s i) := by
  unfold readChange
  apply bind (b' := 0) (q' := 2) (price _ _)
  intro l _ v hv
  apply bind (b' := 0) (q' := 0) (price _ _)
  exact fun _ ht _ hy => measured ((hv.mono ht).sub hy).abs

theorem incident (r : α ↪ ℕ) (s : α ↪ β) (i : α) (L : ℕ) :
    TimedBuilds h (4 * L) 0 Measured (fun _ => readIncident r s i L) := by
  induction L with
  | zero => rw [readIncident]; exact measured (Measured.zero _)
  | succ t ih =>
    simp only [readIncident, Nat.mul_succ]
    apply bind (b' := 0) ih
    intro l _ z hz
    apply bind (b' := 0) (q' := 2) (price _ _)
    intro u hu a ha
    apply bind (b' := 0) (q' := 0) (price _ _)
    intro v hv b hb
    exact measured (((hz.mono hu).mono hv).add ((ha.mono hv).sub hb).abs)

end TimedBuilds

section
namespace TimedBuilds

variable {L d : ℕ} {b M : Table α → ℝ}

abbrev proposalBits (N L d : ℕ) := max (0+d) (2*L+2+L+1) + 1 + N*d

theorem retry (r : α ↪ ℕ) (L : ℕ) (hm : m ≤ 2^d) (hb : Measured h b) (i : α) :
    TimedBuilds h (4 + 4 * L) (0 + Fintype.card α*d) Fixed (fun f => Bucket.retry r L m (b f) i) := by
  unfold Bucket.retry
  apply uniform_fixed (BitsBound.assignment α hm)
  intro B
  apply bind (b' := 0) (change _ _ _)
  intro l hl δ hδ
  apply branch (hδ.le (hb.quarter.mono hl))
  · apply bind_fixed (q' := 0) (b' := 0) (search _ _ _ _ _)
    exact fun _ _ _ => fixed _
  · exact fixed _

theorem countTests {test : Table α → Program α Bool}
    (hp : ∀ l, h ⊆ l → TimedBuilds l q e Fixed test) (n : ℕ) :
    TimedBuilds h (n*q) (n*e) Fixed (fun f => Bucket.countTests (test f) n) := by
  induction n generalizing h with
  | zero => simp only [Bucket.countTests]; exact fixed _
  | succ n ih =>
    simp only [Nat.succ_mul, Nat.add_comm (n*q) q, Nat.add_comm (n*e) e, Bucket.countTests]
    apply bind_fixed (hp _ (List.Subset.refl _))
    intro l hl z
    cases z
    · exact fixed _
    · apply bind_fixed (q' := 0) (b' := 0) (ih (h := l)
        (fun a ha => hp a (fun {_} hq => ha (hl hq))))
      exact fun _ _ _ => fixed _

theorem small (r : α ↪ ℕ) (B : α → Fin m) (L : ℕ) (hm : m ≤ 2^d) (hb : Measured h b) :
    TimedBuilds h (4 * L + 4) (0 + d) Fixed (fun f => Bucket.small r B L (b f)) := by
  unfold Bucket.small
  apply uniform_fixed (BitsBound.finite hm)
  intro k
  apply bind_fixed (b' := 0) (search _ _ _ _ _)
  intro l hl o
  cases o with
  | none => exact fixed _
  | some i =>
    apply bind (q' := 0) (b' := 0) (change _ _ _)
    intro u hu δ hδ
    apply of_public
    exact (hδ.le ((hb.quarter.mono hl).mono hu)).map
      (fun e => if e then some i else none)

theorem row [LinearOrder β] (s : α ↪ β) (A : Finset α) (hM : Measured h M)
    (hL : Fintype.card α ≤ 2 ^ L) :
    TimedBuilds h (8 * L + 8) (2*L + 1) Fixed (fun f => rowSampler s A (M f)) := by
  have hl (U : Finset α) : Nat.clog 2 (ordered s U).length ≤ L :=
    Nat.clog_le_of_le_pow ((List.Nodup.length_le_card (ordered_nodup s U)).trans hL)
  have hd : Disjoint (cover atom (ordered s A)) (cover atom (ordered s Aᶜ)) := by
    rw [cover_ordered, cover_ordered]
    exact disjoint_compl_right
  unfold rowSampler
  apply mass (q := 8*L + 4)
  intro u hu w hw
  apply ratio hw (hM.mono hu)
  · apply mono (b := depth (ordered s A) (ordered s Aᶜ)) (q := 4 * depth (ordered s A) (ordered s Aᶜ) + 4)
    · apply bind_fixed (q' := 0) (b' := 0) (grid atom ∅ hd)
      rintro _ _ (_ | ⟨i,j⟩) <;> exact fixed _
    all_goals
      unfold depth
      have := hl A
      have := hl Aᶜ
      omega
  · exact fixed _

theorem pass [LinearOrder β] (s : α ↪ β) (A : Finset α) (hM : Measured h M)
    (hL : Fintype.card α ≤ 2 ^ L) :
    TimedBuilds h (8 * L + 8) (2*L + 2) Fixed (fun f => passSampler s A (M f)) :=
  half (row s A hM hL) (row s Aᶜ hM hL)

theorem thin (r : α ↪ ℕ) (B : α → Fin m) (L : ℕ) (hb : Measured h b)
    (hM : Measured h M) (o : Option α) :
    TimedBuilds h (4 + 4 * L) 1 Fixed (fun f => Bucket.thin r B L (b f) (M f) o) := by
  cases o with
  | none => exact fixed _
  | some i =>
    simp only [Bucket.thin]
    apply bind (b' := 1) (change _ _ _)
    intro l hl δ hδ
    apply branch (hδ.le (hb.quarter.mono hl))
    · exact fixed _
    apply bind (q' := 0) (b' := 1) (incident _ _ _ _)
    intro u hu H hH
    have hnum : Measured u (fun f => 2 * (L : ℝ) * M f) := by
      simpa only [mul_assoc] using ((((hM.mono hl).mono hu).mul_nat L).twice)
    exact ratio hnum (hH.mul_nat m) (fixed _) (fixed _)

theorem large (r : α ↪ ℕ) (B : α → Fin m) (hb : Measured h b)
    (hM : Measured h M) (hL : Fintype.card α ≤ 2 ^ L) :
    TimedBuilds h (12 * L + 12) (2*L+2+L+1) Fixed (fun f => Bucket.large r B L (b f) (M f)) := by
  unfold Bucket.large
  rw [show 12 * L + 12 = 8 * L + 8 + (4 + 4 * L) by omega]
  apply bind_fixed (b' := 1)
  · apply uniform_fixed (BitsBound.index L)
    exact fun _ => pass _ _ hM hL
  exact fun _ hl o => thin r B L (hb.mono hl) (hM.mono hl) o

theorem proposal (r : α ↪ ℕ) (hm : m ≤ 2^d) (hb : Measured h b)
    (hM : Measured h M) (hL : Fintype.card α ≤ 2 ^ L) :
    TimedBuilds h (12 * L + 12) (proposalBits (Fintype.card α) L d) Fixed (fun f => Bucket.proposal r L m (b f) (M f)) := by
  unfold Bucket.proposal
  apply uniform_fixed (BitsBound.assignment α hm)
  intro B
  exact half ((small r B L hm hb).mono (by omega) (le_max_left _ _))
    ((large r B hb hM hL).mono le_rfl (le_max_right _ _))

end TimedBuilds
end

section
namespace TimedBuilds

variable {b M u : Table α → ℝ} {L d : ℕ}

theorem coin (i : α) (J m k : ℕ) (hC : Measured h M) (hy : Measured h u) :
    TimedBuilds h 0 1 Fixed (fun f => Bucket.coin i (M f) (Bucket.multiplier J m k) (u f)) := by
  have hw := hy.abs.multiplier J m k
  unfold Bucket.coin
  apply branch (hw.le hC)
  · apply ratio hw hC
    · exact of_public (((Measured.zero h).lt hy).map
        (fun e => some (i, decide e)))
    · exact fixed _
  · exact fixed _

theorem corrected (r : α ↪ ℕ) (L J : ℕ) (hm : m ≤ 2^d) (hb : Measured h b)
    (hM : Measured h M) (i : α) (hy : Measured h u) :
    TimedBuilds h (J * (4 + 4 * L)) (J*(0 + Fintype.card α*d)+1) Fixed
      (fun f => Bucket.corrected r L m J (b f) (M f) i (u f)) := by
  unfold Bucket.corrected
  apply bind_fixed (q' := 0) (b' := 1) (countTests (fun l hl => retry r L hm (hb.mono hl) i) J)
  intro l hl k
  exact coin i J m k ((hM.mono hl).cap L J) (hy.mono hl)

theorem finish (r : α ↪ ℕ) (L J : ℕ) (hm : m ≤ 2^d) (hb : Measured h b)
    (hM : Measured h M) (o : Option α) :
    TimedBuilds h (2 + J * (4 + 4 * L)) (0 + (J*(0 + Fintype.card α*d)+1)) Fixed (fun f => Bucket.finish r L m J (b f) (M f) o) := by
  cases o with
  | none => exact fixed _
  | some i =>
    simp only [Bucket.finish]
    apply bind (b' := J*(0 + Fintype.card α*d)+1) (price _ _)
    intro l hl y hy
    have hb' := hb.mono hl
    have ht := (hb'.lt hy.abs).map₂ (hy.abs.le hb'.twice) And
    exact branch ht (corrected r L J hm hb' (hM.mono hl) i hy) (fixed _)

theorem oneScale (r : α ↪ ℕ) (J : ℕ) (hm : m ≤ 2^d) (hb : Measured h b)
    (hM : Measured h M) (hL : Fintype.card α ≤ 2 ^ L) :
    TimedBuilds h (12 * L + 14 + J * (4 + 4 * L))
      (proposalBits (Fintype.card α) L d + (0 + (J*(0 + Fintype.card α*d)+1))) Fixed
      (fun f => Bucket.oneScale r L m J (b f) (M f)) := by
  unfold Bucket.oneScale
  rw [show 12 * L + 14 + J * (4 + 4 * L) =
    12 * L + 12 + (2 + J * (4 + 4 * L)) by omega]
  exact bind_fixed (proposal r hm hb hM hL)
    (fun _ hl o => finish r L J hm (hb.mono hl) (hM.mono hl) o)

/-- Signed output at public scales with an affine measured calibration.
The number of table queries is identical to the real-reply bound. -/
theorem bucket (r : α ↪ ℕ) (J : ℕ) (hM : Measured h M)
    (hL : Fintype.card α ≤ 2 ^ L) :
    TimedBuilds h (12 * L + 14 + J * (4 + 4 * L)) (drawBits (Fintype.card α) L J) Fixed
      (fun f => Bucket.sample r L J (M f)) := by
  unfold Bucket.sample drawBits
  apply branch ((Measured.zero _).lt hM)
  · apply uniform_fixed (BitsBound.index J)
    intro j
    exact oneScale r J (BitsBound.bucket L j.isLt) (hM.level _) hM hL
  · exact fixed _

end TimedBuilds
end
end
end SFM.MeasuredSample

