module

public import SFM.RepairPanels

/-!
# Reserving all phases of a slot sweep

A reader depends only on which local breakpoints have already been
crossed. Every local state is named by the last crossed threshold, or
by the empty prefix. Equal thresholds are crossed simultaneously. This
counts the union of the phase records without any dependence on the
number of sampled phases or on the precision of their probabilities.
-/

@[expose] public section
namespace SFM.Repair.Phases

open Finset
open scoped Classical
noncomputable section

variable {η ι : Type*} [DecidableEq η] [DecidableEq ι] {Q : Type} [DecidableEq Q]

def passed (E : Finset η) (t : η → ℝ) (z : ℝ) := E.filter (fun e => t e < z)

def patterns (E : Finset η) (t : η → ℝ) : Finset (Finset η) :=
  insert ∅ (E.image fun e => E.filter (fun j => t j ≤ t e))

theorem patterns_card (E : Finset η) (t : η → ℝ) : (patterns E t).card ≤ E.card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)

theorem passed_mem (E : Finset η) (t : η → ℝ) (z : ℝ) : passed E t z ∈ patterns E t := by
  rcases (passed E t z).eq_empty_or_nonempty with h | h
  · rw [h]
    exact mem_insert_self _ _
  obtain ⟨e, he, hmax⟩ := exists_max_image (passed E t z) t h
  obtain ⟨he₁, he₂⟩ := mem_filter.mp he
  refine mem_insert_of_mem (mem_image.mpr ⟨e, he₁, ?_⟩)
  ext j
  simp only [passed, mem_filter]
  exact ⟨fun ⟨hj, ht⟩ => ⟨hj, ht.trans_lt he₂⟩,
    fun ⟨hj, ht⟩ => ⟨hj, hmax _ (mem_filter.mpr ⟨hj, ht⟩)⟩⟩

def here (E : Finset η) (hit : η → Finset ι) (i : ι) := E.filter (fun e => i ∈ hit e)

omit [DecidableEq η] in
theorem here_card (I : Finset ι) (E : Finset η) (hit : η → Finset ι)
    {A : ℕ} (hA : ∀ e ∈ E, (hit e).card ≤ A) :
    ∑ i ∈ I, (here E hit i).card ≤ E.card * A := by
  have he : ∑ i ∈ I, (here E hit i).card =
      ∑ e ∈ E, (I.filter fun i => i ∈ hit e).card := by
    simp only [here, card_filter]
    rw [sum_comm]
  rw [he]
  refine le_trans (b := ∑ _e ∈ E, A) (sum_le_sum ?_) (by simp)
  exact fun e he => (card_le_card (show I.filter (fun i => i ∈ hit e) ⊆ hit e from
    fun _ hi => (mem_filter.mp hi).2)).trans (hA e he)

/-- Every recorded name is local to one bin or one tied position. -/
def catalogue (I : Finset ι) (E : Finset η) (hit : η → Finset ι) (t : η → ℝ)
    (read : ι → Finset η → Finset Q) : Finset Q :=
  I.biUnion fun i => (patterns (here E hit i) t).biUnion (read i)

theorem registered {I : Finset ι} (E : Finset η) (hit : η → Finset ι) (t : η → ℝ)
    (read : ι → Finset η → Finset Q) (z : ℝ) {i : ι} (hi : i ∈ I) :
    read i (passed (here E hit i) t z) ⊆ catalogue I E hit t read :=
  fun _ h => mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr ⟨_, passed_mem _ _ _, h⟩⟩

theorem catalogue_cost (I : Finset ι) (E : Finset η) (hit : η → Finset ι) (t : η → ℝ)
    (read : ι → Finset η → Finset Q) {A P : ℕ}
    (hA : ∀ e ∈ E, (hit e).card ≤ A)
    (hp : ∀ i ∈ I, ∀ S ∈ patterns (here E hit i) t, (read i S).card ≤ P) :
    (catalogue I E hit t read).card ≤ (E.card * A + I.card) * P := by
  refine card_biUnion_le.trans ?_
  have hh (i : ι) (hi : i ∈ I) :
      ((patterns (here E hit i) t).biUnion (read i)).card ≤
        ((here E hit i).card + 1) * P :=
    (per_reader (hp i hi)).trans (Nat.mul_le_mul_right _ (patterns_card _ _))
  refine (sum_le_sum hh).trans ?_
  rw [← sum_mul, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (here_card I E hit hA) _)

def residue (K : ℕ) (θ : ℝ) := θ * K - ⌊θ * K⌋₊

theorem residue_bounds (K : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ residue K θ ∧ residue K θ < 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg hθ (Nat.cast_nonneg _))),
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

theorem normalized (K : ℕ) {θ y : ℝ} (hθ : θ ≤ 1) (hy : 1 ≤ y) :
    ⌊y * K - residue K θ⌋₊ = ⌊(y-θ)*K⌋₊ + ⌊θ*K⌋₊ := by
  rw [residue, show y * K - (θ * K - (⌊θ*K⌋₊ : ℝ)) =
    (y-θ)*K + (⌊θ*K⌋₊ : ℝ) by ring]
  exact Nat.floor_add_natCast (mul_nonneg (sub_nonneg.mpr (hθ.trans hy)) (Nat.cast_nonneg _)) _

/-- The endpoint case belongs to the old value. -/
theorem one_drop {K : ℕ} (hK : 0 < K) {y z : ℝ}
    (hy : 1 ≤ y) (hz : 0 ≤ z) (hz' : z < 1) :
    ⌊y * K - z⌋₊ =
      if residue K y < z then ⌊y*K⌋₊ - 1 else ⌊y*K⌋₊ := by
  have hp : (1:ℝ) ≤ y * K := one_le_mul_of_one_le_of_one_le hy (by exact_mod_cast hK)
  have h₀ : 0 ≤ y * K - z := by linarith only [hp, hz']
  have h₁ := Nat.floor_le h₀
  have h₂ := Nat.floor_le (show 0 ≤ y * K by linarith only [hp])
  have h₃ := Nat.lt_floor_add_one (y * K - z)
  have h₅ := Nat.floor_mono (sub_le_self (y * K) hz)
  split
  · next h =>
    rw [residue] at h
    have ht : (⌊y * K - z⌋₊ : ℝ) < ⌊y*K⌋₊ := by linarith only [h, h₁]
    have hb : (⌊y*K⌋₊ : ℝ) < ⌊y * K - z⌋₊ + 2 := by linarith only [hz', h₂, h₃]
    norm_cast at ht hb
    omega
  · next h =>
    rw [residue] at h
    have ht : (⌊y * K⌋₊ : ℝ) < ⌊y*K-z⌋₊ + 1 := by linarith only [h, h₃]
    norm_cast at ht
    omega

end
end SFM.Repair.Phases
