module

public import SFM.BucketPilot
public import SFM.BucketCalibration

/-!
# Pathwise value-query bounds for the absolute pilot

This cost counts only calls to the table. A branch is charged for every
possible oracle answer and both results of each random choice, including
failed tests and clipping. The uniform draws are finite public randomness.
-/

@[expose] public section

namespace SFM.Bucket

open Finset SampleGrid SampleGrid.Program

noncomputable section

variable {α β γ Ω : Type*}

/-- Worst-case bound on the number of table reads. -/
def Calls (q : ℕ) : Program α β → Prop
  | .done _ => True
  | .ask _ k => 0 < q ∧ ∀ x, Calls (q - 1) (k x)
  | .toss _ _ l r => Calls q l ∧ Calls q r

theorem Calls.of_cost {p : Program α β} {q b : ℕ} (h : costBound q b p) : Calls q p := by
  induction p generalizing q b with
  | done => exact True.intro
  | ask S k ih => exact ⟨h.1, fun x => ih x (h.2 x)⟩
  | toss w hw l r il ir => exact ⟨il h.2.1, ir h.2.2⟩

theorem Calls.mono {p : Program α β} {q q' : ℕ} (h : Calls q p) (hle : q ≤ q') :
    Calls q' p := by
  induction p generalizing q q' with
  | done => exact True.intro
  | ask S k ih =>
    exact ⟨h.1.trans_le hle, fun x => ih x (h.2 x) (Nat.sub_le_sub_right hle 1)⟩
  | toss w hw l r il ir => exact ⟨il h.1 hle, ir h.2 hle⟩

theorem Calls.bind {p : Program α β} {k : β → Program α γ} {q q' : ℕ}
    (h : Calls q p) (hk : ∀ x, Calls q' (k x)) : Calls (q + q') (Program.bind k p) := by
  induction p generalizing q with
  | done x => exact (hk x).mono (Nat.le_add_left _ _)
  | ask S j ih =>
    rw [Calls] at h
    rw [Program.bind, Calls, Nat.sub_add_comm h.1]
    exact ⟨h.1.trans_le (Nat.le_add_right _ _), fun x => ih x (h.2 x)⟩
  | toss w hw l r il ir => exact ⟨il h.1, ir h.2⟩

theorem Calls.uniform [Fintype Ω] {k : Ω → Program α β} {q : ℕ} {z : β}
    (h : ∀ w, Calls q (k w)) : Calls q (uniform z k) := by
  unfold Bucket.uniform
  induction (univ : Finset Ω).toList with
  | nil => exact True.intro
  | cons w l ih => exact ⟨h w, ih⟩

theorem calls_countTests {p : Program α Bool} {q : ℕ} (h : Calls q p) (n : ℕ) :
    Calls (n * q) (countTests p n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm, countTests]
    apply Calls.bind h
    intro x
    cases x
    · exact True.intro
    · exact Calls.bind (q' := 0) ih fun _ => True.intro

variable [Fintype α] {m L : ℕ}

theorem calls_search (r : α ↪ ℕ) (B : α → Fin m) (k : Fin m) (L a : ℕ) :
    Calls (4 * L) (search r B k L a) := by
  have hr (l u : ℕ) : Calls 2 (readInterval r B k l u) := by
    simp [Calls, readInterval]
  induction L generalizing a with
  | zero => rw [search]; exact True.intro
  | succ d ih =>
    rw [search, show 4 * (d + 1) = 2 + (2 + 4 * d) by omega]
    apply Calls.bind (hr _ _)
    intro x
    apply Calls.bind (hr _ _)
    intro y
    split <;> exact ih _

variable [DecidableEq α] [LinearOrder β]

theorem calls_trial (α : Type*) [Fintype α] [DecidableEq α] (m : ℕ) :
    Calls 2 (trial α m) := by
  apply Calls.uniform
  intro B
  apply Calls.uniform
  intro k
  simp [groupRead, Program.bind, Calls]

theorem calls_price (s : α ↪ β) (i : α) : Calls 2 (readPrice s i) := by
  simp [readPrice, Calls]

theorem calls_change (r : α ↪ ℕ) (s : α ↪ β) (i : α) : Calls 4 (readChange r s i) :=
  Calls.bind (q' := 2) (calls_price s i) fun _ =>
    Calls.bind (q' := 0) (calls_price r i) fun _ => True.intro

theorem calls_incident (r : α ↪ ℕ) (s : α ↪ β) (i : α) (L : ℕ) :
    Calls (4 * L) (readIncident r s i L) := by
  induction L with
  | zero => exact True.intro
  | succ t ih =>
    rw [readIncident, Nat.mul_succ]
    apply Calls.bind ih
    intro z
    apply Calls.bind (q' := 2) (calls_price _ _)
    intro a
    apply Calls.bind (q' := 0) (calls_price _ _)
    exact fun _ => True.intro

theorem calls_retry (r : α ↪ ℕ) (L m : ℕ) (b : ℝ) (i : α) :
    Calls (4 + 4 * L) (retry r L m b i) := by
  apply Calls.uniform
  intro B
  apply Calls.bind (calls_change _ _ _)
  intro δ
  split
  · apply Calls.bind (q' := 0) (calls_search _ _ _ _ _)
    exact fun _ => True.intro
  · exact True.intro

theorem calls_small (r : α ↪ ℕ) (B : α → Fin m) (L : ℕ) (b : ℝ) :
    Calls (4 * L + 4) (small r B L b) := by
  apply Calls.uniform
  intro k
  apply Calls.bind (calls_search _ _ _ _ _)
  intro o
  cases o
  · exact True.intro
  · apply Calls.bind (q' := 0) (calls_change _ _ _)
    exact fun _ => True.intro

theorem calls_row (s : α ↪ β) (A : Finset α) (M : ℝ) (hL : Fintype.card α ≤ 2 ^ L) :
    Calls (8 * L + 8) (rowSampler s A M) := by
  have hl (U : Finset α) : Nat.clog 2 (ordered s U).length ≤ L :=
    Nat.clog_le_of_le_pow ((List.Nodup.length_le_card (ordered_nodup s U)).trans hL)
  have hg := Calls.of_cost (sample_bound atom ∅ (ordered s A) (ordered s Aᶜ))
  have hg' := hg.mono (show 4 * depth (ordered s A) (ordered s Aᶜ) + 4 ≤ 8 * L + 4 by
    unfold depth
    have := hl A
    have := hl Aᶜ
    omega)
  have hrow : ∀ o, Calls 0 (takeRow A o) := by
    rintro (_ | ⟨i,j⟩) <;> exact True.intro
  have ht := hg'.bind hrow
  rw [rowSampler, readMass, Calls]
  refine ⟨by omega, fun _ => ?_⟩
  rw [Calls]
  refine ⟨by omega, fun _ => ?_⟩
  rw [Calls]
  refine ⟨by omega, fun _ => ?_⟩
  rw [Calls]
  refine ⟨by omega, fun _ => ?_⟩
  exact ⟨ht.mono (by omega), True.intro⟩

theorem calls_pass (s : α ↪ β) (A : Finset α) (M : ℝ) (hL : Fintype.card α ≤ 2 ^ L) :
    Calls (8 * L + 8) (passSampler s A M) :=
  ⟨calls_row s A M hL, calls_row s Aᶜ M hL⟩

theorem calls_large (r : α ↪ ℕ) (B : α → Fin m) (b M : ℝ)
    (hL : Fintype.card α ≤ 2 ^ L) : Calls (12 * L + 12) (large r B L b M) := by
  rw [large, show 12 * L + 12 = 8 * L + 8 + (4 + 4 * L) by omega]
  apply Calls.bind
  · exact Calls.uniform fun _ => calls_pass _ _ _ hL
  intro o
  cases o with
  | none => exact True.intro
  | some i =>
    rw [thin]
    apply Calls.bind (calls_change _ _ _)
    intro δ
    split
    · exact True.intro
    · apply Calls.bind (q' := 0) (calls_incident _ _ _ _)
      exact fun _ => ⟨True.intro, True.intro⟩

theorem calls_proposal (r : α ↪ ℕ) (m : ℕ) (b M : ℝ)
    (hL : Fintype.card α ≤ 2 ^ L) : Calls (12 * L + 12) (proposal r L m b M) := by
  apply Calls.uniform
  intro B
  exact ⟨(calls_small r B L b).mono (by omega), calls_large r B b M hL⟩

theorem calls_finish (r : α ↪ ℕ) (L m J : ℕ) (b M : ℝ) (o : Option α) :
    Calls (2 + J * (4 + 4 * L)) (finish r L m J b M o) := by
  cases o with
  | none => exact True.intro
  | some i =>
    rw [finish]
    apply Calls.bind (calls_price _ _)
    intro y
    split
    · rw [corrected]
      apply Calls.bind (q' := 0) (calls_countTests (calls_retry _ _ _ _ _) _)
      intro k
      unfold coin
      split
      · exact ⟨True.intro, True.intro⟩
      · exact True.intro
    · exact True.intro

/-- Every execution path uses at most this many table reads. In particular
the bound does not assume valid calibration or a submodular reply table. -/
theorem sample_calls (r : α ↪ ℕ) (J : ℕ) (M : ℝ) (hL : Fintype.card α ≤ 2 ^ L) :
    Calls (12 * L + 14 + J * (4 + 4 * L)) (Bucket.sample r L J M) := by
  rw [Bucket.sample]
  split
  · apply Calls.uniform
    intro j
    rw [oneScale, show 12 * L + 14 + J * (4 + 4 * L) =
      12 * L + 12 + (2 + J * (4 + 4 * L)) by omega]
    exact Calls.bind (calls_proposal _ _ _ _ hL) (calls_finish _ _ _ _ _ _)
  · exact True.intro

end

end SFM.Bucket

