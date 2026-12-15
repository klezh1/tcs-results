module

public import SFM.BaseFieldLaunch

/-!
# Charge the entire primary bank

The family decomposition is used twice. A successful retained offer
controls exactly its own cell; the other cells have zero mass or belong
to the isolated-slab estimate. This yields the common primary charge
for every catalog containing the two orientations of every clock.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design.Dispatch
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] 
  {R : Design H k n d} {P : H.Active α}
  [LinearOrder β] {r : α ↪ β} {U : Frame P.layout r (scale P k) Ω}
  {hA : 0 < A} {l : List (Instruction α P.Index)} {τ : Instruction α P.Index → ℝ}
  (D : R.Dispatch P U hA l τ)
open Division

set_option maxHeartbeats 1600000 in
theorem angular {I E : Type} [Fintype I] {Y : Tests E} {h : U.Positive}
    {J : I → Type} {S : ∀ i, U.Setting (J i)}
    (large : Large s n)
    (tests : ∀ i : Active D.marks, (D.bundle i).windows.PrimaryTest s Y h S
      (width i.val.1) (probeCost s n d)) :
    U.Primary s Y h S (U.integral (R.base P)) := by
  have hs : s.p (-32000000) ≤ s.p (-320) * (scale P k).w := by
    change s.p (-32000000) ≤ s.p (-320) * s.p (-31999680)
    rw [s.mul]; exact le_rfl
  refine frame_primary R.bank (lift P) H.q rfl (plateau_pos d).le (plateau_lt d)
    (Repair.Dyadic.unit_pos d) (FilterMesh.grids _ _) (R.mesh_grid P)
    (classify D.marks) (fun i => (D.bundle i).windows)
    (fun i => width i.val.1) (fun _ => probeCost s n d) ?_ ?_
    (fun z => H.center z) (s.nn (-32000000)) le_rfl hs ?_
    (total_cost large R.room D.marks) R.room.directions tests
  · intro i w
    rw [(spec D.marks i w).1]
  · intro o ho i w
    let F := D.bundle i
    have hh := R.field_chosen P U F.cell F.offers w o ho
    have he : F.cell w = w.val := pack D.marks i w
    rw [← he]
    exact hh
  · intro o ho w hw
    exact R.skipped P U (D.skipped w.val w.property) o ho hw

end
end SFM.LiveProgress.Reset.Design.Dispatch
