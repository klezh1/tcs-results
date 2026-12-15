module

public import SFM.BaseFieldPairScale
public import SFM.FiniteMenuDiameter

/-!
# The size of an active primary window

One positive row suffices to bound a cell's width. We do not need
access to the row or to a posterior-dependent choice of threshold.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β}
  (A : Frame P.layout r (scale P k) Ω) {w : Window V d}

theorem active_region (hw : R.active_cell P A w) :
    Nonempty (Region (width w.1) w.2 P.layout.q) := by
  obtain ⟨o,_,hp⟩ := hw
  obtain ⟨i,hi⟩ := Windows.occupied (pull_bound R.bank (lift P) (plateau_pos d).le
    (plateau_lt d) (Repair.Dyadic.unit_pos d) w.1) hp
  exact ⟨i,hi⟩

theorem active_width (hw : R.active_cell P A w) :
    width w.1 ≤ 4*s.p (-15871935) := by
  obtain ⟨o,_,hp⟩ := hw
  let v := w.1
  let F := Folds.profile (Sparse.oracle A o) P.layout.q (pull R.bank (plateau d) (lift P) v)
  have hs : 0 < Folds.sweep (points d) (lo (width v) w.2) (hi (width v) w.2) F := hp
  have hc : Cell v w.2 := by
    obtain ⟨hl,hu⟩ := R.mesh_ends P (Sparse.oracle A o) v w.2 hs
    exact ⟨hl,hu⟩
  obtain ⟨y,_,_,_,hy⟩ := hc.accepts F hs
  have hh : 0 < F y := pos_of_mul_pos_right (hs.trans_le hy) (mul_nonneg zero_le_two (width_pos v).le)
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := profile_pair hh
  have h := (pull_pair R.bank (lift P) P.layout.q (plateau_pos _) (plateau_lt _)
    (Repair.Dyadic.unit_pos d) (plateau_cost _) (s.pzero.ge.trans (s.mono (by decide)))
    v (Reset.tick_lower (H := H) R.tick (P.mark i) (P.mark j)) hi hj).2
  have ht : 4*s.p 64 / plateau d ≤ s.p 65 := by
    apply le_trans _ ((mul_le_mul_of_nonneg_right R.room.contactFactor_le (s.nn 64)).trans_eq
        (s.mul 1 64))
    rw [contactFactor,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (s.nn _))
      (plateau_pos _).le
  have hn := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (s.nn 64)) (plateau_pos d).le
  refine h.trans ((mul_le_mul_of_nonneg_left (Reset.diameter H _ _) hn).trans
    ((mul_le_mul_of_nonneg_right ht (mul_nonneg (by norm_num) (s.nn _))).trans ?_))
  rw [mul_left_comm,s.mul]
  exact le_rfl

end
end SFM.LiveProgress.Reset.Design

