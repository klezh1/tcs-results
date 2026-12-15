module

public import SFM.MeasuredSampleReads

/-!
# Implementing the proposal and retry experiments

The mixture labels, interval search, thinning probabilities and
independent retries all use finite public choices, paid signs or paid
ratios. Clipping handles the full set of inputs even when calibration
fails. The same bounds therefore hold on every branch.
-/

@[expose] public section
namespace SFM.MeasuredSample.Builds

open Finset SampleGrid Bucket Interleave
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α] [DecidableEq α]
    {h : History α} {m L q : ℕ} {b M : Table α → ℝ}

theorem retry (r : α ↪ ℕ) (L m : ℕ) (hb : Measured h b) (i : α) :
    Builds h (4 + 4 * L) Fixed (fun f => Bucket.retry r L m (b f) i) := by
  unfold Bucket.retry
  apply uniform_fixed
  intro B
  apply bind (change _ _ _)
  intro l hl δ hδ
  apply branch (hδ.le (hb.quarter.mono hl))
  · apply bind_fixed (q' := 0) (search _ _ _ _ _)
    exact fun _ _ _ => fixed _
  · exact fixed _

theorem countTests {test : Table α → Program α Bool}
    (hp : ∀ l, h ⊆ l → Builds l q Fixed test) (n : ℕ) :
    Builds h (n*q) Fixed (fun f => Bucket.countTests (test f) n) := by
  induction n generalizing h with
  | zero => simp only [Bucket.countTests]; exact fixed _
  | succ n ih =>
    simp only [Nat.succ_mul, Nat.add_comm (n*q) q, Bucket.countTests]
    apply bind_fixed (hp _ (List.Subset.refl _))
    intro l hl z
    cases z
    · exact fixed _
    · apply bind_fixed (q' := 0) (ih (h := l)
        (fun a ha => hp a (fun {_} hq => ha (hl hq))))
      exact fun _ _ _ => fixed _

theorem small (r : α ↪ ℕ) (B : α → Fin m) (L : ℕ) (hb : Measured h b) :
    Builds h (4 * L + 4) Fixed (fun f => Bucket.small r B L (b f)) := by
  unfold Bucket.small
  apply uniform_fixed
  intro k
  apply bind_fixed (search _ _ _ _ _)
  intro l hl o
  cases o with
  | none => exact fixed _
  | some i =>
    apply bind (q' := 0) (change _ _ _)
    intro u hu δ hδ
    apply of_public
    exact (hδ.le ((hb.quarter.mono hl).mono hu)).map
      (fun e => if e then some i else none)

theorem row [LinearOrder β] (s : α ↪ β) (A : Finset α) (hM : Measured h M)
    (hL : Fintype.card α ≤ 2 ^ L) :
    Builds h (8 * L + 8) Fixed (fun f => rowSampler s A (M f)) := by
  have hl (U : Finset α) : Nat.clog 2 (ordered s U).length ≤ L :=
    Nat.clog_le_of_le_pow ((List.Nodup.length_le_card (ordered_nodup s U)).trans hL)
  have hd : Disjoint (cover atom (ordered s A)) (cover atom (ordered s Aᶜ)) := by
    rw [cover_ordered, cover_ordered]
    exact disjoint_compl_right
  unfold rowSampler
  apply mass (q := 8*L + 4)
  intro u hu w hw
  apply ratio hw (hM.mono hu)
  · apply mono (q := 4 * depth (ordered s A) (ordered s Aᶜ) + 4)
    · apply bind_fixed (q' := 0) (grid atom ∅ hd)
      rintro _ _ (_ | ⟨i,j⟩) <;> exact fixed _
    · unfold depth
      have := hl A
      have := hl Aᶜ
      omega
  · exact fixed _

theorem pass [LinearOrder β] (s : α ↪ β) (A : Finset α) (hM : Measured h M)
    (hL : Fintype.card α ≤ 2 ^ L) :
    Builds h (8 * L + 8) Fixed (fun f => passSampler s A (M f)) :=
  half (row s A hM hL) (row s Aᶜ hM hL)

theorem thin (r : α ↪ ℕ) (B : α → Fin m) (L : ℕ) (hb : Measured h b)
    (hM : Measured h M) (o : Option α) :
    Builds h (4 + 4 * L) Fixed (fun f => Bucket.thin r B L (b f) (M f) o) := by
  cases o with
  | none => exact fixed _
  | some i =>
    simp only [Bucket.thin]
    apply bind (change _ _ _)
    intro l hl δ hδ
    apply branch (hδ.le (hb.quarter.mono hl))
    · exact fixed _
    apply bind (q' := 0) (incident _ _ _ _)
    intro u hu H hH
    have hnum : Measured u (fun f => 2 * (L : ℝ) * M f) := by
      simpa only [mul_assoc] using ((((hM.mono hl).mono hu).mul_nat L).twice)
    exact ratio hnum (hH.mul_nat m) (fixed _) (fixed _)

theorem large (r : α ↪ ℕ) (B : α → Fin m) (hb : Measured h b)
    (hM : Measured h M) (hL : Fintype.card α ≤ 2 ^ L) :
    Builds h (12 * L + 12) Fixed (fun f => Bucket.large r B L (b f) (M f)) := by
  unfold Bucket.large
  rw [show 12 * L + 12 = 8 * L + 8 + (4 + 4 * L) by omega]
  apply bind_fixed
  · apply uniform_fixed
    exact fun _ => pass _ _ hM hL
  exact fun _ hl o => thin r B L (hb.mono hl) (hM.mono hl) o

theorem proposal (r : α ↪ ℕ) (m : ℕ) (hb : Measured h b)
    (hM : Measured h M) (hL : Fintype.card α ≤ 2 ^ L) :
    Builds h (12 * L + 12) Fixed (fun f => Bucket.proposal r L m (b f) (M f)) := by
  unfold Bucket.proposal
  apply uniform_fixed
  intro B
  exact half ((small r B L hb).mono (by omega)) (large r B hb hM hL)

end
end SFM.MeasuredSample.Builds
