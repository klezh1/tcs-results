module

public import SFM.BaseFieldStratum
public import SFM.BaseFieldFold
import Mathlib.Tactic.Positivity

/-!
# The complete separating family of primary fields

Each dyadic scale uses its own clipped coordinates and thresholds.
The additional direction q/16 pays for positional displacement and
has centered width zero.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Widths
noncomputable section

variable {α : Type*} [Fintype α] {μ : α → α → ℝ} {A ε ζ : ℝ} {n : ℕ}

abbrev PrimarySlot (N n : ℕ) := Option (Fin (n+1) × RampSlot N)

abbrev Bank (μ : α → α → ℝ) (A ζ : ℝ) (n : ℕ) :=
  (j : Fin (n+1)) → Stratum μ (span ζ j.val) A

theorem bank_exists [DecidableEq α] (h : Anchor.Geometry univ μ)
    (hζ : 0 < ζ) (hA : 2 * (bins (Fintype.card α) : ℝ) ≤ A) (n : ℕ) :
    Nonempty (Bank μ A ζ n) :=
  ⟨fun j => Classical.choice (stratum_exists h (span_pos hζ j.val) hA)⟩

def positions (q : α → ℝ) := fun i => q i / 16

omit [Fintype α] in
theorem positions_diff (q : α → ℝ) (i j : α) :
    |positions q i - positions q j| = |q i - q j| / 16 := by
  unfold positions
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<16)]

theorem positions_width [DecidableEq α] {f : Finset α → ℝ} (he : f ∅ = 0) (q : α → ℝ) :
    centeredWidth f q (positions q) = 0 := by
  have hp : q + positions q = ((17:ℝ)/16) • q := by
    funext i
    simp only [positions, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hm : q - positions q = ((15:ℝ)/16) • q := by
    funext i
    simp only [positions, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [centeredWidth, hp, hm, Lovasz.nonneg_smul he q (by norm_num : (0:ℝ) ≤ 17/16),
    Lovasz.nonneg_smul he q (by norm_num : (0:ℝ) ≤ 15/16)]
  ring

def primaryMap (S : Bank μ A ζ n) (ε : ℝ) (q : α → ℝ) :
    PrimarySlot (Fintype.card α) n → α → ℝ
  | none => positions q
  | some (j,z) => fun i => roundRamp ε ζ j.val ((S j).raw z i)

theorem span_cover {x : ℝ} (hζ : 0 < ζ) (hx : ζ ≤ x) (hx' : x ≤ span ζ n) :
    ∃ j : Fin (n+1), span ζ j.val ≤ x ∧ x ≤ 2 * span ζ j.val := by
  let T := (range (n+1)).filter fun k => span ζ k ≤ x
  have hne : T.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega),
    by simpa only [span_zero]⟩⟩
  let j := T.max' hne
  have hj : j ∈ T := T.max'_mem hne
  obtain ⟨hk, h₁⟩ := mem_filter.mp hj
  have hlt := mem_range.mp hk
  refine ⟨⟨j,hlt⟩, h₁, ?_⟩
  change x ≤ 2 * span ζ j
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with he | he
  · rw [he]
    exact hx'.trans (le_mul_of_one_le_left (span_pos hζ n).le one_le_two)
  · by_contra! hh
    have h₂ : j+1 ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),
      by rw [span_succ]; exact hh.le⟩
    exact (Nat.not_succ_le_self j) (T.le_max' (j+1) h₂)

theorem rounded_pair {x y : ℝ} (hε : ε < 1) (hζ : 0 < ζ)
    (h : plateauPair (span ζ n) x y) :
    |roundRamp ε ζ n x - roundRamp ε ζ n y| = span ζ n := by
  obtain ⟨hu, hv⟩ := ramp_endpoints hε hζ n
  apply plateau_gap (span_pos hζ n).le
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨h₁ ▸ hu, h₂ ▸ hv⟩
  · exact Or.inr ⟨h₁ ▸ hu, h₂ ▸ hv⟩

theorem primary_separates (S : Bank μ A ζ n) (q : α → ℝ)
    (hε : ε < 1) (hζ : 0 < ζ) (hA : 0 < A) (i j : α)
    (hfloor : μ i j = 0 ∨ ζ ≤ μ i j) (htop : μ i j ≤ span ζ n) :
    ∃ z, μ i j + |q i - q j| / 16 ≤
      4 * |primaryMap S ε q z i - primaryMap S ε q z j| := by
  rcases le_or_gt (μ i j) (|q i - q j| / 16) with hh | hh
  · refine ⟨none, ?_⟩
    rw [primaryMap, positions_diff]
    linarith only [hh, abs_nonneg (q i - q j)]
  have hpos : 0 < μ i j := lt_of_le_of_lt (by positivity) hh
  obtain ⟨k, h₁, h₂⟩ := span_cover hζ (hfloor.resolve_left hpos.ne') htop
  obtain ⟨z, hz⟩ := (S k).raw_witness (span_pos hζ k.val).le hA i j h₁
  refine ⟨some (k,z), ?_⟩
  rw [primaryMap, rounded_pair hε hζ hz]
  linarith

theorem primary_lip (S : Bank μ A ζ n) (q : α → ℝ)
    (he : 0 ≤ ε) (hε : ε < 1) (hn : (n:ℝ)*ε ≤ 1/2)
    (hζ : 0 < ζ) (hA : 0 ≤ A) (i j : α)
    (hfloor : μ i j = 0 ∨ ζ ≤ μ i j) (z : PrimarySlot (Fintype.card α) n) :
    |primaryMap S ε q z i - primaryMap S ε q z j| ≤
      (2*A + 1) * (μ i j + |q i - q j| / 16) := by
  have hm := hfloor.elim (fun h => h.ge) (hζ.le.trans ·)
  have hp : 0 ≤ |q i - q j| / 16 := by positivity
  rcases z with _ | ⟨k,z⟩
  · rw [primaryMap, positions_diff]
    exact (le_add_of_nonneg_left hm).trans
      (le_mul_of_one_le_left (add_nonneg hm hp) (by linarith))
  have hl := (S k).raw_lip hA z i j
  simp only [primaryMap]
  rcases hfloor with hz | hz
  · rw [hz, mul_zero, abs_nonpos_iff, sub_eq_zero] at hl
    rw [hl, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (add_nonneg hm hp)
  have hk : (k.val : ℝ) * ε ≤ 1 / 2 := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)) he).trans hn
  have hi := (S k).raw_range (span_pos hζ _).le z i
  have hj := (S k).raw_range (span_pos hζ _).le z j
  apply le_trans (ramp_lip he hε hζ hk hi.1 hi.2 hj.1 hj.2)
  linarith only [hl, hz, mul_nonneg (show 0 ≤ 2*A+1 by positivity) hp]

end
end SFM.BaseField
