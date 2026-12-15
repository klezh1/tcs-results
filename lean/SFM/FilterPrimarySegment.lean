module
public import SFM.FilterPrimaryScene
public import SFM.FilterPilotPrefix

/-!
# Physical identities after augmenting the metric

The extra coordinates only affect comparisons within the four bands.
They preserve both signed sets, the actual preceding set and the gap.
The operative cost now dominates the radial truncation of D+.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot
open Widths Folds Interleave PriceTransport
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (v : Direction (Fintype.card V) d) {j : ℤ}
  (x : Region (width v) j P.layout.q) (hA : 0 < A) (t : ℝ × Fin (phases d))

theorem primary_segment (hs : Fintype.card α ≤ n) :
    (R.primaryScene P v x hA t).Segment (prior P.layout (width v) j) (block P.layout (width v) j) := by
  have hp := R.pilot_segment P v x hA t hs
  exact ⟨hp.nodup,hp.before,hp.size,fun i hi l hl hil =>
    (hp.separate i hi l hl hil).trans (le_max_left _ _)⟩

theorem primary_ordered :
    (R.primaryScene P v x hA t).Ordered (block P.layout (width v) j) :=
  block_ordered P.layout x

theorem primary_stock (hs : Fintype.card α ≤ n) :
    (R.primaryScene P v x hA t).Stock :=
  (R.primary_segment P v x hA t hs).stock (represented P.layout x)

theorem primary_center (i : P.Index) (hi : i ∈ block P.layout (width v) j) :
    (R.primaryScene P v x hA t).q ((R.primaryScene P v x hA t).label i) = P.layout.q i :=
  congrArg P.layout.q (assign_val P.layout x hi)

theorem primary_cost (i : P.Index) (hi : i ∈ block P.layout (width v) j)
    (l : P.Index) (hl : l ∈ block P.layout (width v) j) :
    (scale P k).cost (some i) (some l) ≤ (R.primaryScene P v x hA t).cost i l := by
  change _ ≤ boosted P k (s.p (-14912000)) (assign x i).val (assign x l).val
  rw [assign_val P.layout x hi,assign_val P.layout x hl]
  exact min_le_left _ _

theorem primary_table (f : Finset α → ℝ) :
    (R.primaryScene P v x hA t).localTable f (prior P.layout (width v) j) (block P.layout (width v) j) =
      FilterPilot.localTable (width v) j P.layout.q (Competitor.table P.layout.A f) :=
  quotient_eq P.layout x f

theorem primary_J (f : Finset α → ℝ) :
    (R.primaryScene P v x hA t).mainWitness.J f (prior P.layout (width v) j)
      (block P.layout (width v) j) =
      budget (width v) j P.layout.q (Competitor.table P.layout.A f) (R.both P) := by
  rw [Scene.Witness.J,R.primary_table]
  rfl

variable (hl : lo (width v) j < t.1) (ht : t.1 ≤ hi (width v) j)
include hl ht

theorem primary_gap (f : Finset α → ℝ) :
    (R.primaryScene P v x hA t).gap f (prior P.layout (width v) j) (block P.layout (width v) j) =
      Folds.profile (Competitor.table P.layout.A f) P.layout.q (pull R.bank (plateau d) (lift P) v) t.1 :=
  R.pilot_gap P v x hA t f hl ht

theorem primary_predecessor :
    let U := R.primaryScene P v x hA t
    let φ := pull R.bank (plateau d) (lift P) v
    prior P.layout (width v) j ∪ cover P.layout.A (U.band (block P.layout (width v) j) 3) =
      (upperSet (P.layout.q + φ) t.1 ∩ upperSet (P.layout.q - φ) t.1).biUnion P.layout.A := by
  refine Eq.trans ?_ (R.pilot_predecessor P v x hA t hl ht)
  let l := block P.layout (width v) j
  refine congrArg (prior P.layout (width v) j ∪ ·) ?_
  exact ((R.primaryScene P v x hA t).cover_both l).trans ((R.pilotScene P v x hA t).cover_both l).symm

end
end SFM.LiveProgress.Reset.Design
