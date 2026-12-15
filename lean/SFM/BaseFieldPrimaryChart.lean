module

public import SFM.BaseFieldPrimaryOrdinal
public import SFM.BaseFieldChartLocal
public import SFM.FilterFreeze

/-!
# A primary comparison word independent of its physical layout

Coordinates are indexed by the positions of the active atoms. The
truncated maximum coordinate distance dominates the actual metric,
so a comparison installed for this larger distance is valid in every
layout with the same coordinates.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot InformationCost Repair
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α]
  (R : Design H k n d) (P : H.Active α) (v : Direction (Fintype.card V) d)
  {j : ℤ} (x : Region (width v) j P.layout.q) (hA : 0 < A) (t : ℝ × Fin (phases d))

def primaryEnvelope :
    Port.Envelope (R.primaryScene P v x hA t) (enumeration P v j) := by
  let S := R.primaryScene P v x hA t
  let e := enumeration P v j
  let z := fun w => S.z w ∘ e
  have hC := zero_le_one.trans S.one
  exact {
    D := frozen z S.C
    metric := frozen_metric z hC
    dominates := fun i b => frozen_dominates z hC i b
      (boosted_le P k (e i).val (e b).val) (S.separates (e i) (e b))
    separate := frozen_separates z S.C
    cap := frozen_bound z S.C
    room := (R.primary_span v hA).2
  }

def primaryMirror :=
  (R.primaryEnvelope P v x hA t).mirror (localPort P v x) rfl
    (local_free P v x) (R.local_label P v x hA t)

variable (hs : Fintype.card α ≤ n)

def primaryChart : Port.Chart (Augmented V d) :=
  (R.primaryMirror P v x hA t).chart (local_order P v x)
    rfl (R.primary_stock P v x hA t hs) (R.primary_ordered P v x hA t)

def primaryDesign : (R.primaryScene P v x hA t).Design (block P.layout (width v) j) :=
  (R.primaryMirror P v x hA t).install (local_order P v x)
    rfl (R.primary_stock P v x hA t hs) (R.primary_ordered P v x hA t)

theorem chart_built :
    (R.primaryDesign P v x hA t hs).Built (R.primaryScene P v x hA t).mainWitness
      (prior P.layout (width v) j) :=
  (R.primaryMirror P v x hA t).install_built (local_order P v x)
    rfl (R.primary_stock P v x hA t hs) (R.primary_ordered P v x hA t)

theorem primary_acts :
    (R.primaryDesign P v x hA t hs).acts =
      (R.primaryChart P v x hA t hs).choose.acts.map
        (fun I => ((localPort P v x).push I).anchor) :=
  (R.primaryMirror P v x hA t).install_built_acts (local_order P v x)
    rfl (R.primary_stock P v x hA t hs) (R.primary_ordered P v x hA t)

end
end SFM.LiveProgress.Reset.Design
