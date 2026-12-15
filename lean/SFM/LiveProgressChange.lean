module

public import SFM.LiveProgressReset

/-!
# Change of the reset sparse metric from birth

Outside the exposed set both angles and the two-sided comparison of
raw distances require no additive error. For all other pairs the
additive error is charged to an exposed endpoint. The resulting
perturbation is the same for every smaller support.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Finset CenterUpdate Layers
open scoped Classical
noncomputable section

variable {V Ω σ κ : Type*} [Fintype V] [Fintype Ω] [Fintype κ]
  {s : Budget.Scale} (H : Current s V Ω σ κ)

def original := H.intervals.angle ∅ (s.p (-31360000)) H.birth.p H.rounding.toReal

theorem original_trial : Positions H.birth.p ∅ (s.p (-31360000)) H.birth.p := by
  refine ⟨H.birth.p_range, ?_, fun _ _ => rfl⟩
  intro i
  rw [sub_self, abs_zero]
  exact mul_nonneg (by norm_num) (s.nn _)

theorem original_close (i : V) : |H.q i - original H i| ≤ 7 * s.p (-31360000) := by
  have h := H.intervals.angle_all H.rounding (original_trial H) (s.mono (by decide))
    (s.mono (by decide)) i
  exact (abs_sub_le _ (H.birth.p i) _).trans (by
    change |H.birth.p i - original H i| ≤ _ at h
    linarith only [h,H.q_birth i,s.mono (show (-31999680 : ℤ) ≤ -31360000 by decide)])

def old_distance (r : ℝ) (i j : V) := r * H.birth.d i j

theorem old_pseudo {r : ℝ} (h : 0 ≤ r) : IsPseudometric (old_distance H r) where
  self i := by simp [old_distance,H.birth.d_pseudo.self]
  symm i j := by rw [old_distance, old_distance, H.birth.d_pseudo.symm]
  triangle i j k := by
    unfold old_distance
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (H.birth.d_pseudo.triangle _ _ _) h

variable [Fintype σ]

def exposed := H.intervals.exposed H.marks (s.p (-31360000))

theorem exposed_count (hm : (H.marks.card : ℝ) ≤ s.p 2240000) :
    ((exposed H).card : ℝ) ≤ s.p 2944000 :=
  H.intervals.exposure_scaled s (s.mono (by decide)) (s.mono (by decide)) H.small hm

theorem marked {i : V} (hi : i ∈ H.marks) : i ∈ exposed H :=
  H.intervals.exposed_iff.mpr (.inl hi)

theorem fixed {i : V} (hi : i ∉ exposed H) : original H i = H.q i :=
  (H.intervals.outside (empty_subset _) (original_trial H) H.trial
    (rep := id) (rep' := id) (fun _ _ => rfl) (fun _ _ => rfl)
    H.rounding.toReal hi).1

def allowance (s : Budget.Scale) := 4 * s.p (-31360000)

theorem allowance_nn (s : Budget.Scale) : 0 ≤ allowance s :=
  mul_nonneg (by norm_num) (s.nn _)

theorem allowance_le (s : Budget.Scale) : allowance s ≤ s.p (-31359999) := by
  unfold allowance
  linarith only [s.nn (-31360000),s.step_le (show (-31360000 : ℤ) < -31359999 by decide)]

def shift (i : V) := if i ∈ exposed H then allowance s else 0

theorem shift_nn (i : V) : 0 ≤ shift H i := by
  unfold shift
  split
  · exact allowance_nn s
  · exact le_rfl

theorem shift_le (i : V) : shift H i ≤ allowance s := by
  unfold shift
  split
  · exact le_rfl
  · exact allowance_nn s

theorem changed (i : V) : |H.q i - original H i| ≤ 8 * shift H i := by
  unfold shift
  split
  · unfold allowance
    linarith only [original_close H i,s.nn (-31360000)]
  · rename_i hi
    rw [fixed H hi, sub_self, abs_zero,mul_zero]

theorem distance_change (i j : V) :
    H.reset.raw i j ≤ 2 * H.birth.d i j + (shift H i + shift H j)/2 ∧
    H.birth.d i j ≤ 2 * H.reset.raw i j + (shift H i + shift H j)/2 := by
  have hd := H.birth.d_pseudo.nonneg i j
  by_cases h : i ∉ exposed H ∧ j ∉ exposed H
  · have ht := H.birth.off_gap H.reset H.marks H.base_fresh (xi_small s)
      (H.base_mass.trans (reject_small s)) (b_small s) H.base_off
      (mt (marked H) h.1) (mt (marked H) h.2)
    constructor <;> linarith only [ht,hd,shift_nn H i,shift_nn H j]
  have ha : 4 * s.p (-31360000) ≤ shift H i + shift H j := by
    by_cases hi : i ∈ exposed H
    · rw [show shift H i = allowance s from ite_eq_left hi]
      exact le_add_of_nonneg_right (shift_nn H j)
    · have hj : j ∈ exposed H := by_contra fun hj => h ⟨hi,hj⟩
      rw [show shift H j = allowance s from ite_eq_left hj]
      exact le_add_of_nonneg_left (shift_nn H i)
  have he := H.birth.fresh_range H.reset H.base_fresh (xi_small s) i j
  have hf := abs_sub_le_iff.mp (H.reset.d_close H.base_mass i j)
  constructor <;> linarith only [he,hf,ha,hd,s.nn (-31360000)]

theorem change {k : κ} (hr : H.G.factor k ≤ s.p (-960000)) :
    Sparse.Change (edge (old_distance H (H.G.factor k)) (original H))
      (edge (H.G.scaled k) H.q) (shift H) (allowance s) := by
  have hn := H.G.factor_nonneg k
  have hh : H.G.factor k ≤ 1 := hr.trans ((b_small s).trans (by norm_num))
  refine Sparse.change_edge (old_pseudo H hn) (H.G.scaled_pseudo k) (shift_nn H)
    (shift_le H) ?_ ?_ (changed H)
  · intro i j
    change H.G.factor k * H.reset.raw i j ≤ 2 * (H.G.factor k * H.birth.d i j) + _
    have hv := mul_le_mul_of_nonneg_left (distance_change H i j).1 hn
    have hu := mul_le_of_le_one_left (div_nonneg (add_nonneg (shift_nn H i) (shift_nn H j))
      zero_le_two) hh
    linarith only [hv,hu]
  · intro i j
    change H.G.factor k * H.birth.d i j ≤ 2 * (H.G.factor k * H.reset.raw i j) + _
    have hv := mul_le_mul_of_nonneg_left (distance_change H i j).2 hn
    have hu := mul_le_of_le_one_left (div_nonneg (add_nonneg (shift_nn H i) (shift_nn H j))
      zero_le_two) hh
    linarith only [hv,hu]

end
end SFM.LiveProgress.Reset
