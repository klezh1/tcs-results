module

public import SFM.SlabLocalMesh

/-!
# Slab and angular counts at the stated birth scales

Choose the exact width and guard powers and the shared dyadic mesh.
The explicit bound on the number of angular positions holds with the
two additional fixed labels, and before any later exposures.
-/

@[expose] public section
namespace SFM.SlabLocal.Birth
open Finset CenterUpdate Repair.Dyadic Budget
open scoped Classical
noncomputable section

variable {α : Type*} (s : Scale) (x : α → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)

def scaled : Line α where
  x := x
  w := s.p (-31999680)
  g := s.p (-32000704)
  width := s.positive _
  guard := s.positive _
  room := by
    linarith only [s.step_le (show (-32000704 : ℤ) < -32000703 by decide),
      s.step_le (show (-32000703 : ℤ) < -31999680 by decide),s.nn (-32000704)]
  box := hx

theorem width_inverse : 2 / s.p (-31999680) = 2 * s.p 31999680 := by
  rw [div_eq_iff (s.positive _).ne',mul_assoc,s.mul,
    show (31999680:ℤ) + -31999680 = 0 by decide,s.pzero,mul_one]

theorem grid_fine {d : ℕ} (hd : Good s d) : 3 * unit d ≤ s.p (-31999680) := by
  linarith only [hd.upper,s.step_le (show (-32000384 : ℤ) < -31999680 by decide),
    s.nn (-32000384)]

variable [Fintype α]

theorem slab_count :
    (Fintype.card ↥(scaled s x hx).slots : ℝ) ≤ 2 * s.p 31999680 :=
  (scaled s x hx).count_slots.trans_eq (width_inverse s)

theorem slab_size (z : (scaled s x hx).slots) :
    (((scaled s x hx).intervals.labels z).card : ℝ) ≤ s.p 32000 := by
  refine ((scaled s x hx).count_labels z).trans ?_
  change s.p (-31999680) / (80*s.p (-32000704)) ≤ s.p 32000
  rw [div_le_iff₀ (mul_pos (by norm_num : 0 < (80:ℝ)) (s.positive _)),
    mul_left_comm,s.mul]
  exact (s.mono (by decide)).trans (le_mul_of_one_le_left (s.nn _) (by norm_num))

theorem occupancy {d : ℕ} (hd : Good s d) (hn : (Fintype.card α : ℝ) ≤ s.n+2) (R : ℝ) :
    ((univ.image ((scaled s x hx).intervals.angle ∅ R x (point d))).card : ℝ) ≤
      862 * s.p 31999680 := by
  refine ((scaled s x hx).count_angles d R (grid_fine s hd)).trans ?_
  change 2/s.p (-31999680) +
    5 * (2*s.p (-31999680) + 160*s.p (-32000704)*Fintype.card α) / unit d ≤ _
  rw [width_inverse]
  have hlarge : 32 ≤ s.n := by
    have h := s.step_le (show (0:ℤ) < 32000000 by decide)
    rwa [s.unit,s.pzero,mul_one] at h
  have hc : (Fintype.card α : ℝ) ≤ 17/16*s.n := by linarith only [hn,hlarge]
  have hg : s.p (-32000704) * s.n = s.p 31999680 * s.p (-32000384) := by
    rw [← s.unit,s.mul,s.mul]
    rfl
  have hw : s.p (-31999680) ≤ s.p 31999680 * s.p (-32000384) := by
    rw [s.mul]
    exact s.mono (by decide)
  have h : 5 * (2*s.p (-31999680) + 160*s.p (-32000704)*Fintype.card α) / unit d ≤
      860 * s.p 31999680 := by
    rw [div_le_iff₀ (unit_pos d)]
    linarith only [hw,hg,mul_le_mul_of_nonneg_left hc (s.nn (-32000704)),
      mul_le_mul_of_nonneg_left hd.lower (s.nn 31999680)]
  linarith only [h]

theorem occupancy_pow {d : ℕ} (hd : Good s d) (hn : (Fintype.card α : ℝ) ≤ s.n+2) (R : ℝ) :
    ((univ.image ((scaled s x hx).intervals.angle ∅ R x (point d))).card : ℝ) ≤
      s.p 31999682 := by
  linarith only [occupancy s x hx hd hn R,s.step_le (show (31999680:ℤ) < 31999681 by decide),
    s.step_le (show (31999681:ℤ) < 31999682 by decide),s.nn 31999680]

end
end SFM.SlabLocal.Birth
