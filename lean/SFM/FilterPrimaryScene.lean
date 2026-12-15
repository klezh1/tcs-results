module
public import SFM.FilterPilotSegment

/-!
# The augmented ordering experiment

Thresholds are still obtained by folding the primary bank. The signed
comparison mesh also includes the auxiliary fields on the selected
support. It therefore separates the full transport metric of the
retained experiment, including on atoms inside that support.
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

abbrev Augmented (V : Type) [Fintype V] (d : ℕ) := Core V d ⊕ Sparse.Slot (Fintype.card V)
abbrev distortion (V : Type) [Fintype V] := 2 * Boost.distortion (Fintype.card V)

theorem primary_batch (hA : 0 < A) :
    Sparse.Batch (phases d) (slots d A) (FilterPilot.start v) (spacing v A) (pitch v A)
      P.layout.q (R.both P) :=
  batch v hA (fun i => ⟨⟨P.layout.lo i,P.layout.hi i⟩,R.aligned_q P i⟩)
    (fun u i => ⟨(R.bounded P u i).trans (by norm_num),R.aligned P u i⟩)

omit [Fintype σ] [DecidableEq V] in
theorem boosted_le (k : κ) (i l : P.Index) :
    boosted P k (s.p (-14912000)) i l ≤ 2 := by
  have hm := (Sparse.contract_le (H.G.available k) H.G.raw (lift P i) (lift P l)).trans
    (H.reset.raw_le _ _)
  exact max_le (pilot_cost_le P i l) ((mul_le_of_le_one_right (s.nn _) hm).trans
    ((s.mono (show (-14912000:ℤ) ≤ 0 by decide)).trans (s.pzero.le.trans one_le_two)))

include R in
omit [Fintype α] [DecidableEq α] in
theorem primary_span (hA : 0 < A) :
    max (distortion V * pitch v A) (Sparse.SceneScale.floor s / 2) ≤ (n:ℝ) ∧
    2 + 2 * (distortion V * pitch v A) ≤
      2^Sparse.SceneScale.depth n * (Sparse.SceneScale.floor s/2) := by
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left (Boost.distortion_le R.room.auxiliary) zero_le_two)
    ((pitch_le v hA).trans (size_height v)) (pitch_pos v hA).le (mul_nonneg zero_le_two (s.nn _))
  have hk := s.step_le (show (1:ℤ) < 32000000 by decide)
  rw [s.unit,R.size] at hk
  have hn : (32:ℝ) ≤ n := by exact_mod_cast Sparse.SceneScale.large R.size
  have hd : Sparse.SceneScale.floor s ≤ (n:ℝ) :=
    (s.mono (show (-32000320:ℤ) ≤ 32000000 by decide)).trans_eq (s.unit.trans R.size)
  unfold distortion
  exact ⟨max_le (by linarith only [hu,hk,hn]) (by linarith only [hd,hn]),
    le_trans (by linarith only [hu,hk,hn]) (Sparse.SceneScale.reach R.size)⟩

variable (x : Region (width v) j P.layout.q) (hA : 0 < A) (t : ℝ × Fin (phases d))

def primaryScene : Scene α P.Index (Region (width v) j P.layout.q) (Augmented V d) where
  atom := P.layout.A
  disjoint := P.members_disjoint
  label := assign x
  q := P.layout.q ∘ labels (width v) j P.layout.q
  z w := R.both P w ∘ labels (width v) j P.layout.q
  D i l := boosted P k (s.p (-14912000)) i.val l.val
  metric := ((Boost.pseudo H.G k H.q (s.nn (-14912000))).restrict (lift P)).restrict
    (labels (width v) j P.layout.q)
  C := distortion V
  one := by unfold distortion;linarith only [Boost.distortion_ge (Fintype.card V)]
  separates i l := R.net.separates (install P) R.room.auxiliary (mesh_bound R.tick) (R.separates P)
    i.val l.val
  lip i l := (boost_floor P k _).center i.val l.val
  F := (R.pilotScene P v x hA t).F
  G := (R.pilotScene P v x hA t).G
  N := slots d A
  a := FilterPilot.start v
  b := Slots.first (FilterPilot.start v) (spacing v A) t.2
  u := pitch v A
  h := width v
  tracks := ((R.primary_batch P v hA).restrict (labels (width v) j P.layout.q)).tracks t.2
  pitch := pitch_le v hA
  span := (R.pilotScene P v x hA t).span
  n := n
  size := (R.pilotScene P v x hA t).size
  depth := Sparse.SceneScale.depth n
  levels := Sparse.SceneScale.depth_pos R.size
  depth_le := Sparse.SceneScale.depth_upper R.size
  d := Sparse.SceneScale.floor s
  floor := s.positive _
  lower := Sparse.SceneScale.lower R.size
  upper := (R.primary_span v hA).1
  aspect i l := (add_le_add_left (boosted_le P k i.val l.val) _).trans
    ((R.primary_span v hA).2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
  tie_aspect i l := (boosted_le P k i.val l.val).trans
    ((le_add_of_nonneg_right (mul_nonneg zero_le_two
      (mul_nonneg (show 0 ≤ distortion V from mul_nonneg zero_le_two
        ((by norm_num : (0:ℝ) ≤ 4).trans (Boost.distortion_ge _))) (pitch_pos v hA).le))).trans
      (R.primary_span v hA).2)

end
end SFM.LiveProgress.Reset.Design
