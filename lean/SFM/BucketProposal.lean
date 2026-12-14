module

public import SFM.BucketSampler
public import SFM.BucketProgram
import Mathlib.Tactic.FieldSimp

/-!
# Proposal probabilities in the absolute pilot

The input order doubles as the public tie rule. A proposed label with small
change can only come from the search. A large change can only come from
the grid, where thinning is legal by the incident-mass inequality. On a
fresh bucket assignment the two cases together lose just the search miss.
-/

@[expose] public section

namespace SFM.Bucket

open Finset SignBase SampleGrid SampleGrid.Program

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {m L : ℕ} {r : α ↪ ℕ}
variable {f : Finset α → ℝ} {D M b : ℝ}

/-- Hypotheses for sampling after a valid calibration. -/
structure Calibrated (r : α ↪ ℕ) (f : Finset α → ℝ) (L : ℕ) (D M : ℝ) : Prop where
  data : Valid f (reference r f) D
  bound : budget (reference r f) D ≤ M
  positive : 0 < M
  depth : 0 < L
  ranks : ∀ i, r i < 2 ^ L

theorem Calibrated.size (h : Calibrated r f L D M) : Fintype.card α ≤ 2 ^ L := by
  let e : α → Fin (2 ^ L) := fun i => ⟨r i, h.ranks i⟩
  have hi : Function.Injective e := fun _ _ he => r.injective (congrArg Fin.val he)
  simpa using Fintype.card_le_of_injective e hi

theorem Calibrated.norm (h : Calibrated r f L D M) :
    ∑ i, |reference r f i| ≤ M :=
  (h.data.norm_le h.data.base).trans h.bound

theorem Calibrated.width (h : Calibrated r f L D M) : D ≤ M := by
  have hs : 0 ≤ ∑ i, |reference r f i| := sum_nonneg fun _ _ => abs_nonneg _
  refine le_trans ?_ h.bound
  unfold budget
  linarith only [hs, h.data.width_nonneg]

/-- Search only the selected bucket, then check the actual price change. -/
def small (r : α ↪ ℕ) (B : α → Fin m) (L : ℕ) (b : ℝ) : Program α (Option α) :=
  uniform none fun k : Fin m =>
    bind (fun o => match o with
      | none => .done none
      | some i => bind (fun δ => .done (if δ ≤ b / 4 then some i else none))
          (readChange r (refineRank r B) i))
      (search r B k L 0)

theorem small_law [NeZero m] (r : α ↪ ℕ) (f : Finset α → ℝ) (B : α → Fin m) (L : ℕ)
    (b : ℝ) (i : α) :
    mean f (hit i) (small r B L b) =
      (if |prices r f B i - reference r f i| ≤ b / 4 ∧
        locate r f B (B i) L 0 = some i then 1 else 0) / m := by
  rw [small, mean_uniform, avg, Fintype.card_fin, sum_eq_single_of_mem (B i) (mem_univ _)]
  · rw [mean_bind, mean_search]
    cases he : locate r f B (B i) L 0 with
    | none => simp [mean, hit]
    | some j =>
      by_cases hj : j = i
      · subst j
        simp only [mean_bind, mean_change, mean, hit, prices, reference]
        split <;> rename_i hδ <;> simp [hδ]
      · simp only [mean_bind, mean_change, mean, hit, Option.some.injEq, hj, and_false,
          ↓reduceIte]
        split <;> simp [hj]
  · intro k _ hk
    rw [mean_bind, mean_search]
    cases he : locate r f B k L 0 with
    | none => simp [mean, hit]
    | some j =>
      have hj : j ≠ i := fun e => hk (by rw [← e]; exact (locate_bucket he).symm)
      simp only [mean_bind, mean_change, mean, hit]
      split <;> simp [hj]

/-- Zero outside the large-change case. The clipping has no effect on a
valid calibration when the large-change test passes. -/
def thin (r : α ↪ ℕ) (B : α → Fin m) (L : ℕ) (b M : ℝ) : Option α → Program α (Option α)
  | none => .done none
  | some i =>
    bind (fun δ =>
      if δ ≤ b / 4 then .done none else
        bind (fun H => .toss (fraction (2 * L * M) (m * H)) (fraction_valid _ _)
          (.done (some i)) (.done none)) (readIncident r (refineRank r B) i L))
      (readChange r (refineRank r B) i)

def large (r : α ↪ ℕ) (B : α → Fin m) (L : ℕ) (b M : ℝ) : Program α (Option α) :=
  bind (thin r B L b M) (uniform none fun t : Fin L =>
    passSampler (stage r (refineRank r B) t) (lowBit (refineRank r B) t) M)

theorem Calibrated.thinning (h : Calibrated r f L D M) (B : α → Fin m)
    (hmb : 8 * L * M ≤ m * b) (i : α)
    (hi : b / 4 < |prices r f B i - reference r f i|) :
    2 * L * M ≤ m * incident r (refineRank r B) f L i := by
  have hle : b / 4 ≤ incident r (refineRank r B) f L i :=
    hi.le.trans (incident_dominates h.data.submod r (refineRank r B) h.size i)
  linarith only [hmb, mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m)]

theorem Calibrated.large_law [NeZero m] (h : Calibrated r f L D M) (B : α → Fin m)
    (hmb : 8 * L * M ≤ m * b) (i : α) :
    mean f (hit i) (large r B L b M) =
      if |prices r f B i - reference r f i| ≤ b / 4 then 0 else (1 : ℝ) / m := by
  have : NeZero L := ⟨h.depth.ne'⟩
  have hn : mean f (hit i) (thin r B L b M none) = 0 := by simp [thin, mean, hit]
  have hz (j) (hj : j ≠ i) : mean f (hit i) (thin r B L b M (some j)) = 0 := by
    rw [thin, mean_bind, mean_change]
    split
    · simp [mean, hit]
    · simp [mean_bind, mean_incident, mean, hit, hj]
  rw [large, mean_single _ _ _ i _ hn hz, mean_uniform]
  change gridProbability r (refineRank r B) f L M i * _ = _
  rw [h.data.gridProbability_law r _ h.width h.positive h.depth i, thin, mean_bind,
    mean_change]
  change _ * mean _ _ (if |prices r f B i - reference r f i| ≤ b / 4 then _ else _) = _
  split
  · simp [mean, hit]
  · next ht =>
    rw [mean_bind, mean_incident, mean, mean, mean]
    simp only [hit, ↓reduceIte, reduceCtorEq, mul_one, mul_zero, add_zero]
    have hp : 0 < 2 * (L : ℝ) * M :=
      mul_pos (mul_pos two_pos (Nat.cast_pos.mpr h.depth)) h.positive
    have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have he := mass_mul_fraction hp.le (h.thinning B hmb i (lt_of_not_ge ht))
    rw [eq_div_iff hm.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hp.ne']
    rw [one_mul, mul_comm _ (m : ℝ), ← mul_assoc]
    exact he

/-- Fair choice of the two branches, on a fresh uniform assignment. The
selected scale is checked later, at the proposed label only. -/
def proposal (r : α ↪ ℕ) (L m : ℕ) (b M : ℝ) : Program α (Option α) :=
  uniform none fun B : α → Fin m =>
    .toss (1 / 2) (by constructor <;> norm_num) (small r B L b) (large r B L b M)

theorem Calibrated.proposal_law [NeZero m] (h : Calibrated r f L D M)
    (hmb : 8 * L * M ≤ m * b) (i : α) :
    mean f (hit i) (proposal r L m b M) =
      (1 - failure r f (reference r f) L m b i) / (2 * m) := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [proposal, mean_uniform, eq_div_iff (mul_pos two_pos hm).ne', ← avg_mul,
    failure]
  conv_rhs => rw [← avg_const (Ω := α → Fin m) 1, ← avg_sub]
  congr 1
  funext B
  rw [mean, small_law, h.large_law B hmb i, miss]
  by_cases hd : |prices r f B i - reference r f i| ≤ b / 4 <;>
    by_cases hs : locate r f B (B i) L 0 = some i <;>
    simp [hd, hs] <;> field_simp <;> ring

theorem Calibrated.failure_le [NeZero m] (h : Calibrated r f L D M)
    (hmb : 128 * M ≤ m * b) (hb : 0 < b) (i : α) (hy : b ≤ |reference r f i|) :
    failure r f (reference r f) L m b i ≤ 1 / 16 := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  apply le_of_mul_le_mul_right _ (show 0 < b / 4 by positivity)
  refine (h.data.failure_bound (m := m) (h.ranks i) hb hy).trans ?_
  rw [div_le_iff₀ hm]
  linarith only [h.bound, hmb]

end

end SFM.Bucket
