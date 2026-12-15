module

public import SFM.LiveProgressCurrent
public import SFM.LiveProgressSeries

/-!
# The primary, auxiliary and sparse coordinate lists at a live center

All three lists use the same dyadic unit and the same representatives.
The single auxiliary support is indexed by its actual level. Its initial
rounding can use a finer mesh than the common center mesh.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Finset BaseField Repair CenterUpdate
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}

abbrev Core (V : Type) [Fintype V] (d : ℕ) := PrimarySlot (Fintype.card V) d

def slope (V : Type) [Fintype V] (d : ℕ) := Sparse.beta 4 (Fintype.card (Core V d)) / 4

def plateau (d : ℕ) := 1 / (2 * ((d : ℝ) + 1))

theorem plateau_pos (d : ℕ) : 0 < plateau d := by unfold plateau; positivity

theorem plateau_lt (d : ℕ) : plateau d < 1 := by
  rw [plateau, div_lt_one (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) d]

theorem plateau_cost (d : ℕ) : (d : ℝ) * plateau d ≤ 1 / 2 := by
  rw [plateau, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

structure Room (s : Budget.Scale) (V : Type) [Fintype V] (d : ℕ) : Prop where
  levels : 1024 * (Sparse.levels (Fintype.card V) : ℝ) ≤ s.p 1
  primary : 512 * (Fintype.card (Core V d) : ℝ)^3 ≤ s.p 1
  auxiliary : (Fintype.card (Sparse.Slot (Fintype.card V)) : ℝ) ≤ s.p 1

omit [DecidableEq V] in
theorem Room.slope_lower (R : Room s V d) :
    s.p (-1) ≤ Sparse.beta 4 (Fintype.card (Core V d)) := by
  have hp : 0 < (Fintype.card (Core V d) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Sparse.beta, ← one_div, le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left R.primary (s.nn (-1))
  rw [s.mul, show s.p (-1 + 1) = 1 from s.pzero] at h
  linarith only [h]

omit [DecidableEq V] in
theorem Room.slope_min (R : Room s V d) : s.p (-2) ≤ slope V d := by
  unfold slope
  linarith only [R.slope_lower, s.nn (-2), s.step_le (show (-2 : ℤ) < -1 by decide)]

omit [DecidableEq V] in
theorem slope_max (V : Type) [Fintype V] (d : ℕ) : slope V d ≤ 1 := by
  have hp : 1 ≤ (Fintype.card (Core V d) : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hc : 0 < (Fintype.card (Core V d) : ℝ) := zero_lt_one.trans_le hp
  rw [slope, Sparse.beta, ← one_div, div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)]
  linarith only [one_le_pow₀ hp (n := 3)]

omit [DecidableEq V] in
theorem slope_budget (V : Type) [Fintype V] (d : ℕ) :
    4 * slope V d ≤ Sparse.beta 4 (Fintype.card (Core V d)) := by
  rw [slope]
  exact (mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)).le

omit [DecidableEq V] in
theorem Room.bins_le (R : Room s V d) : 2 * (bins (Fintype.card V) : ℝ) ≤ s.p 64 := by
  apply le_trans _ (R.levels.trans (s.mono (show (1 : ℤ) ≤ 64 by decide)))
  rw [bins, Nat.cast_mul]
  norm_num [← mul_assoc]

def meshSize (d : ℕ) := (Dyadic.unit d) ^ 3 / 16

theorem mesh_pos (d : ℕ) : 0 < meshSize d :=
  div_pos (pow_pos (Dyadic.unit_pos d) _) (by norm_num)

theorem mesh_bound (hd : Dyadic.Good s d) : meshSize d ≤ s.p (-96000000) := by
  have hu := hd.range.2.trans (s.mono (show (-32000383 : ℤ) ≤ -32000000 by decide))
  apply le_trans (div_le_self (pow_nonneg (Dyadic.unit_pos d).le 3) (by norm_num : (1:ℝ) ≤ 16))
  apply le_trans (pow_le_pow_left₀ (Dyadic.unit_pos d).le hu 3)
  rw [pow_succ, sq, s.mul, s.mul]
  exact le_rfl

structure Design (H : Current s V Ω σ κ) (k : κ) (n d : ℕ) where
  size : s.n = n
  tick : Dyadic.Good s d
  mesh : H.rounding.toReal = Dyadic.point d
  level : s.p (-960000) ≤ H.G.factor k
  room : Room s V d
  bank : Bank H.G.base (s.p 64) (Dyadic.unit d) d
  aux : Sparse.Slot (Fintype.card V) → V → ℝ
  net : Boost.Net H.G k (s.p (-14912000)) (meshSize d) aux
  sheets : Sheets H n (slope V d) (Dyadic.unit d)

theorem design (hn : s.n = n) (hd : Dyadic.Good s d)
    (hm : H.rounding.toReal = Dyadic.point d)
    (hk : s.p (-960000) ≤ H.G.factor k) (R : Room s V d) :
    Nonempty (Design H k n d) := by
  obtain ⟨b⟩ := bank H R.bins_le d
  obtain ⟨w,hw⟩ := Boost.exists_net H.G k (s.p (-14912000)) (meshSize d)
    (s.nn _) (mesh_pos d)
  obtain ⟨X⟩ := sheets H ⟨hd.lower,hd.upper⟩ hn R.slope_min (slope_max V d) R.levels
  exact ⟨hn,hd,hm,hk,R,b,w,hw,X⟩

namespace Design
variable [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)

def base := primary P R.bank (plateau d)
def both := Boost.fields (lift P) (R.base P) R.aux

theorem separates (i j : P.Index) :
    ∃ u, edge H.G.base H.q (lift P i) (lift P j) ≤
      4 * |R.base P u i - R.base P u j| :=
  Reset.separates P R.bank R.tick (plateau_lt _) (s.positive _) i j

theorem scored :
    Boost.Scores (score (R.both P) P.angular) (boosted P k (s.p (-14912000)))
      (2 * Boost.distortion (Fintype.card V)) (2 * s.p 64 + 1 + 16) := by
  have ha := s.pzero.ge.trans (s.mono (show (0 : ℤ) ≤ 64 by decide))
  exact R.net.score_input (install P) H.reset.raw_le (fun _ => H.q_range _)
    R.room.auxiliary (s.nn _) (s.mono (by decide)) (mesh_bound R.tick) (by linarith only [ha])
    (R.separates P) (bound P R.bank (plateau_pos _).le (plateau_lt _))
    (lip P R.bank R.tick (plateau_pos _).le (plateau_lt _) (plateau_cost _) (s.nn _))

theorem transport :
    PriceTransport.Mesh.Geometry (boosted P k (s.p (-14912000))) (Boost.radii P.angular)
      (score (R.both P) P.angular) (2 * Boost.distortion (Fintype.card V))
      (2 * s.p 64 + 1 + 16) :=
  (boost_floor P k _).geometry (R.scored P)
    (by linarith only [Boost.distortion_ge (Fintype.card V)]) (by linarith only [s.nn 64])

include R in
theorem fine :
    PriceTransport.Mesh.Fine (boosted P k (s.p (-14912000))) (Boost.radii P.angular)
      (2 * Boost.distortion (Fintype.card V)) (Nat.clog 2 (n^2)) :=
  (boost_floor P k _).fine R.size (mul_le_mul_of_nonneg_left
    (Boost.distortion_le R.room.auxiliary) zero_le_two)

end Design
end
end SFM.LiveProgress.Reset
