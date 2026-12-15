module
public import SFM.FilterPilotActual
public import SFM.FilterPilotWindow
public import SFM.SparseSceneScale
public import SFM.BaseFieldRectangle

/-!
# A physical primary scene

The pilot compares the original atom labels. The window embedding
restricts the signed fields and the metric. Its earlier prefix is the
physical union of atoms above the enlargement.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot
open Widths Folds PriceTransport
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (v : Direction (Fintype.card V) d) {j : ℤ}

def pilotCost (i l : P.Index) := edge H.G.base H.q (lift P i) (lift P l)

omit [Fintype σ] [DecidableEq V] in
theorem pilot_floor : Boost.Floor s (pilotCost P) P.layout.q :=
  metric_floor P (fun _ _ => le_rfl)

omit [Fintype σ] [DecidableEq V] in
theorem pilot_cost_le (i l : P.Index) : pilotCost P i l ≤ 2 := by
  have he : |H.q (lift P i) - H.q (lift P l)| ≤ 1 := by
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (H.q_range _).1).trans (H.q_range _).2,
       (sub_le_self _ (H.q_range _).1).trans (H.q_range _).2⟩
  unfold pilotCost edge
  linarith only [he,base_le H (lift P i) (lift P l)]

omit [Fintype α] [DecidableEq α] [DecidableEq V] in
theorem bounded_ratio (hu : 0 < A) (hn : s.n = n) :
    2 + 2 * (4 * pitch v A) ≤ 2^Sparse.SceneScale.depth n * (Sparse.SceneScale.floor s/2) := by
  have hl : (32:ℝ) ≤ n := by exact_mod_cast Sparse.SceneScale.large hn
  exact le_trans (by linarith only [hl,(pitch_le v hu).trans (size_height v)])
    (Sparse.SceneScale.reach hn)

variable (x : Region (width v) j P.layout.q) (hA : 0 < A) (t : ℝ × Fin (phases d))

def pilotScene : Scene α P.Index (Region (width v) j P.layout.q) (Core V d) where
  atom := P.layout.A
  disjoint := P.members_disjoint
  label := assign x
  q := P.layout.q ∘ labels (width v) j P.layout.q
  z w := R.base P w ∘ labels (width v) j P.layout.q
  D i l := pilotCost P i.val l.val
  metric := ((edge_pseudo H.G.base_pseudo H.q).restrict (lift P)).restrict
    (labels (width v) j P.layout.q)
  C := 4
  one := by norm_num
  separates i l := R.separates P i.val l.val
  lip i l := (pilot_floor P).center i.val l.val
  F := upperSet ((P.layout.q + pull R.bank (plateau d) (lift P) v) ∘ labels (width v) j P.layout.q) t.1
  G := upperSet ((P.layout.q - pull R.bank (plateau d) (lift P) v) ∘ labels (width v) j P.layout.q) t.1
  N := slots d A
  a := FilterPilot.start v
  b := Slots.first (FilterPilot.start v) (spacing v A) t.2
  u := pitch v A
  h := width v
  tracks := ((R.pilot_batch P v hA).restrict (labels (width v) j P.layout.q)).tracks t.2
  pitch := pitch_le v hA
  span i l := by
    change P.layout.q i.val - P.layout.q l.val ≤ _
    linarith only [i.property.2,l.property.1,difference v j,width_pos v]
  n := n
  size := lt_of_lt_of_le (by decide : 0 < 32) (Sparse.SceneScale.large R.size)
  depth := Sparse.SceneScale.depth n
  levels := Sparse.SceneScale.depth_pos R.size
  depth_le := Sparse.SceneScale.depth_upper R.size
  d := Sparse.SceneScale.floor s
  floor := s.positive _
  lower := Sparse.SceneScale.lower R.size
  upper := Sparse.SceneScale.upper R.size (by
    have hl := s.step_le (show (0:ℤ) < 1 by decide)
    rw [s.pzero] at hl
    linarith only [hl]) (pitch_pos v hA).le
      (((pitch_le v hA).trans (size_height v)).trans (by norm_num))
  aspect i l := (add_le_add_left (pilot_cost_le P i.val l.val) _).trans
    ((bounded_ratio v hA R.size).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
  tie_aspect i l := (pilot_cost_le P i.val l.val).trans
    ((le_add_of_nonneg_right (mul_nonneg zero_le_two
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (pitch_pos v hA).le))).trans (bounded_ratio v hA R.size))

end
end SFM.LiveProgress.Reset.Design
