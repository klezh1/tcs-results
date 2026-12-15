module
public import SFM.SparseCanon

/-!
# Invariance of both comparison scores under a table offset
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField Interleave PriceTransport
noncomputable section

variable {B α ι Z : Type} [DecidableEq α]
  [Fintype B] [DecidableEq B] [Fintype Z]
  {R : Scene α ι B Z} {l : List ι}
  (f : Finset α → ℝ) (c : ℝ)

theorem subtract_cost (A : ι → Finset α) (I : Instruction α ι) (t : ℝ) :
    I.cost A (fun U => f U-c) t = I.cost A f t := by
  simp only [Instruction.cost,Pilot.cap]
  refine congrArg (2 * ·) (sum_congr rfl ?_)
  intro k _
  simp only [Pass.volume,Interleave.mass]
  ring

theorem subtract_bill (A : ι → Finset α) (t : Instruction α ι → ℝ) (a : List (Instruction α ι)) :
    measuredBill A (fun U => f U-c) t a = measuredBill A f t a := by
  simp only [measuredBill,subtract_cost]

theorem subtract_M (T : R.Design l) (P : Finset α) (t : Instruction α ι → ℝ) :
    T.M (fun U => f U-c) P t = T.M f P t := by
  have h (z : ι → ℝ) : Interleave.price R.atom (fun U => f U-c) z =
      Interleave.price R.atom f z := by
    funext S i
    simp only [Interleave.price,sub_sub_sub_cancel_right]
  have g : R.localTable (fun U => f U-c) P l = R.localTable f P l := by
    funext S
    simp only [Scene.localTable,PriceTransport.quotient,sub_sub_sub_cancel_right]
  simp only [Scene.Design.M,Scene.loss,Scene.score,Slots.priceScan,h,Scene.gap,g,subtract_bill]

theorem subtract_L (T : R.Design l) (t : Instruction α ι → ℝ) :
    T.L (fun U => f U-c) t = T.L f t := subtract_bill f c _ _ _

end
end SFM.Sparse
