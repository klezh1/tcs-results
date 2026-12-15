module

public import SFM.FilterMeshMasks

/-!
# Exact evaluation of the primary contribution from the common grid

One measured form is used for each direction of the original bank.
All of these forms have a common multiplier. Their readings on the
physical history give the entire primary contribution to the exchange
charge at every retained row.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows
open Folds Widths FilterMesh
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : FiniteMenu.Global n} {D : Site ν f M.target l ρ P.layout}
  (U : D.Measurements r (scale P k))

theorem mesh_width (A : Frame P.layout r (scale P k) Ω) (o : Ω) :
    (∑ v : Direction (Fintype.card V) d, ∑ y ∈ points d, levelGap (points d) y *
      Folds.profile (Sparse.oracle A o) P.layout.q (pull R.bank (plateau d) (lift P) v) y) =
    A.integral (R.base P) o := by
  have hz := Repair.Dyadic.unit_pos d
  have hf : Sparse.oracle A o ∅ = 0 := by
    simp [Sparse.oracle,Competitor.table,(A.V o).normalized]
  have hw := pull_total R.bank (lift P) H.q (plateau_pos _).le (plateau_lt _) hz hf
    (FilterMesh.grids (Fintype.card V) d) (R.mesh_grid P)
  refine Eq.trans ?_ hw.symm
  conv_rhs => rw [Fintype.sum_sigma]
  refine sum_congr rfl fun v _ => ?_
  exact (sweep_split (height_pos hz v) (points d)
    (Folds.profile (Sparse.oracle A o) P.layout.q (pull R.bank (plateau d) (lift P) v))).symm

theorem mesh_integral (o : Ω) (ho : o ∈ ν.support) :
    (∑ v : Direction (Fintype.card V) d, step d *
      (Repair.meshTotal P.layout.q (pull R.bank (plateau d) (lift P) v)
        (Masks.project ρ P.layout.A) (-4) (step d) (ticks d)).eval (f o)) =
    U.frame.integral (R.base P) o := by
  refine Eq.trans ?_ (R.mesh_width P U.frame o)
  refine sum_congr rfl fun v _ => ?_
  rw [Repair.meshTotal_eval _ _ _ (FilterMesh.mesh d) (f o)
    (f o (RestrictionAudit.expand ρ ∅)),sweep_all,U.sparse_table M o ho]

end
end SFM.LiveProgress.Reset.Design
