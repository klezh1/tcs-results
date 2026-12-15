module

public import SFM.BaseFieldPrimaryChart

/-!
# Equality of charts on unchanged windows

Equality of fields at corresponding ordinal labels controls both the
folded threshold tests and the dominant metric. Neither chart depends
on the temporary choice of a seed for an unused label.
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

variable {H' : Current s V Ω σ κ} {k' : κ} {β : Type} [Fintype β] [DecidableEq β]
    (R' : Design H' k' n d) (P' : H'.Active β) (x' : Region (width v) j P'.layout.q)
    (hs : Fintype.card α ≤ n) (hs' : Fintype.card β ≤ n)
    (he : lengthAt P v j = lengthAt P' v j)
    (hq : ∀ i, P.layout.q ((block P.layout (width v) j).get i) =
      P'.layout.q ((block P'.layout (width v) j).get (Fin.cast he i)))
    (hz : ∀ z i, R.both P z ((block P.layout (width v) j).get i) =
      R'.both P' z ((block P'.layout (width v) j).get (Fin.cast he i)))

include hq hz

set_option maxHeartbeats 1200000 in
theorem primaryChart_eq : R.primaryChart P v x hA t hs = R'.primaryChart P' v x' hA t hs' := by
  let E := R.primaryEnvelope P v x hA t
  let E' := R'.primaryEnvelope P' v x' hA t
  let X (i : Fin (lengthAt P v j)) := (block P.layout (width v) j).get i
  let X' (i : Fin (lengthAt P v j)) := (block P'.layout (width v) j).get (Fin.cast he i)
  have hφ (i : Fin (lengthAt P v j)) : pull R.bank (plateau d) (lift P) v (X i) =
      pull R'.bank (plateau d) (lift P') v (X' i) :=
    R.pull_eq P v R' P' _ _ (fun w => hz w i)
  refine Port.Chart.same he rfl rfl rfl rfl hq hz ?_ rfl ?_ ?_ rfl rfl rfl rfl rfl rfl rfl rfl
  · intro i b
    change min (2:ℝ) (distortion V * univ.sup' univ_nonempty
      (fun w => |R.both P w (X i) - R.both P w (X b)|)) =
      min (2:ℝ) (distortion V * univ.sup' univ_nonempty
      (fun w => |R'.both P' w (X' i) - R'.both P' w (X' b)|))
    have hc : (fun w => |R.both P w (X i) - R.both P w (X b)|) =
        (fun w => |R'.both P' w (X' i) - R'.both P' w (X' b)|) := by
      funext w
      exact congrArg abs (congrArg₂ (· - ·) (hz w i) (hz w b))
    rw [hc]
  · intro i
    refine (E.left i).trans (Iff.trans ?_ (E'.left _).symm)
    refine (Widths.mem_upperSet _ _ _).trans (Iff.trans ?_ (Widths.mem_upperSet _ _ _).symm)
    exact Iff.of_eq (congrArg (t.1 ≤ ·) (congrArg₂ (· + ·) (hq i) (hφ i)))
  · intro i
    refine (E.right i).trans (Iff.trans ?_ (E'.right _).symm)
    refine (Widths.mem_upperSet _ _ _).trans (Iff.trans ?_ (Widths.mem_upperSet _ _ _).symm)
    exact Iff.of_eq (congrArg (t.1 ≤ ·) (congrArg₂ (· - ·) (hq i) (hφ i)))

end
end SFM.LiveProgress.Reset.Design
