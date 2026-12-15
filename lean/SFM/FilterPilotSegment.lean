module
public import SFM.FilterPilotScene

/-!
# Ordered physical segments and their greedy prices

The arbitrary extension of the restricted score map does not affect
the scene's quotient. In particular the comparison law may use the
actual scanned prices without fixing an extra optimizer.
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
  (x : Region (width v) j P.layout.q) (hA : 0 < A) (t : ℝ × Fin (phases d))

omit [Fintype σ] [DecidableEq V] in
theorem atom_bound : Fintype.card P.Index ≤ Fintype.card α := by
  rw [Fintype.card_coe]
  exact card_image_le.trans card_univ.le

theorem pilot_segment (hs : Fintype.card α ≤ n) :
    (R.pilotScene P v x hA t).Segment (prior P.layout (width v) j) (block P.layout (width v) j) := by
  refine ⟨P.layout.nodup.filter _,all_sep P.layout,(block_length P.layout).trans
    ((atom_bound P).trans hs),?_⟩
  intro i hi l hl hil
  change s.p (-32000320) ≤ pilotCost P (assign x i).val (assign x l).val
  rw [assign_val P.layout x hi,assign_val P.layout x hl]
  exact (pilot_floor P).distinct i l hil

theorem pilot_ordered :
    (R.pilotScene P v x hA t).Ordered (block P.layout (width v) j) :=
  block_ordered P.layout x

theorem pilot_stock (hs : Fintype.card α ≤ n) :
    (R.pilotScene P v x hA t).Stock :=
  (R.pilot_segment P v x hA t hs).stock (represented P.layout x)

theorem pilot_table (f : Finset α → ℝ) :
    (R.pilotScene P v x hA t).localTable f (prior P.layout (width v) j) (block P.layout (width v) j) =
      FilterPilot.localTable (width v) j P.layout.q (Competitor.table P.layout.A f) :=
  quotient_eq P.layout x f

theorem pilot_J (f : Finset α → ℝ) :
    (R.pilotScene P v x hA t).mainWitness.J f (prior P.layout (width v) j)
      (block P.layout (width v) j) =
      budget (width v) j P.layout.q (Competitor.table P.layout.A f) (R.base P) := by
  rw [Scene.Witness.J,R.pilot_table]
  rfl

theorem pilot_gap (f : Finset α → ℝ)
    (hl : lo (width v) j < t.1) (ht : t.1 ≤ hi (width v) j) :
    (R.pilotScene P v x hA t).gap f (prior P.layout (width v) j) (block P.layout (width v) j) =
      Folds.profile (Competitor.table P.layout.A f) P.layout.q (pull R.bank (plateau d) (lift P) v) t.1 := by
  rw [Scene.gap,R.pilot_table]
  exact restricted_profile (pull_bound R.bank (lift P) (plateau_pos d).le
    (plateau_lt d) (Repair.Dyadic.unit_pos d) v) hl ht _ _

end
end SFM.LiveProgress.Reset.Design
