module

public import SFM.BaseFieldPhysical
public import SFM.InternalPriceLinear
import Mathlib.Tactic.Positivity

/-!
# From activated lists of public comparisons to signed settings

The order used on each activated window is the one represented by the
local ledger. Its measured transport budget is the sum of the phase caps.
The proof keeps the payment estimate separate from execution, so bad
calibrations can be charged to their alarm probability.
-/

@[expose] public section
namespace SFM.BaseField
open Finset Slab SlabSlack InternalPrice LiveProgress
noncomputable section

variable {α ι σ β Ω W : Type}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {q : Scale ι}
  [Fintype W] [DecidableEq W] {A : Frame D r q Ω} {s : Budget.Scale}

structure Execution (A : Frame D r q Ω) (s : Budget.Scale) (W : Type)
    [Fintype W] [DecidableEq W] where
  order : List W
  nodup : order.Nodup
  full : order.toFinset = univ
  p : W → ℝ
  valid : ∀ w, 0 ≤ p w ∧ p w ≤ 1
  old : Ω → W → List ι
  newOrder : Ω → W → List ι
  acts : Ω → W → List (Instruction α ι)
  origin : ∀ o, order.flatMap (old o) = D.order
  ledger : ∀ o w, Ledger D.A (Pieces.start D.A (old o) order w)
    (old o w) (newOrder o w) (acts o w)
  phase : Ω → W → Instruction α ι → ℝ
  support : ∀ o w, ∀ I ∈ acts o w, I.phase (phase o w I)
  metric : Ω → W → ι → ι → ℝ
  K : ℕ
  d : Ω → ℝ
  floor : ∀ o, s.p (-32000321) ≤ d o
  usable : ∀ o w, Usable D.A (metric o w) (d o) K (acts o w)

namespace Execution
variable (E : Execution A s W)

def L (o : Ω) (w : W) := measuredBill D.A (A.V o).f (E.phase o w) (E.acts o w)

def plan : LinearPlan A s (PilotRoute.Key α ι) W where
  ls := E.order
  nodup := E.nodup
  full := E.full
  p := E.p
  valid := E.valid
  old := E.old
  new := E.newOrder
  path := fun o w => paths D.A (E.phase o w) (E.acts o w)
  sites := fun _ => PilotRoute.site D.A
  origin := E.origin
  permute o w := (E.ledger o w).perm.symm
  changes o w x := (E.ledger o w).changes (Competitor.partition_of_perm D (.refl _)).separate
    (E.usable o w) (E.support o w) (Pieces.start_exists D.A (E.old o) E.order w) r (A.V o).f x
  dist := fun o _ => E.d o
  d := E.d
  floor := E.floor
  length := fun _ _ => le_rfl
  L := E.L
  cost o w := path_cost (Competitor.partition_of_perm D (.refl _)).separate
    ((s.positive _).trans_le (E.floor o)).le (E.usable o w) (E.support o w)
    (A.V o).submodular

theorem cap (o : Ω) (w : W) : 0 ≤ E.L o w := by
  unfold L measuredBill
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨I,_,rfl⟩ := List.mem_map.mp hx
  exact I.nonnegative D.A (A.V o).f (Competitor.partition_of_perm D (.refl _)).separate
    (A.V o).submodular _

/-- The effective score divisor may be the square or cube of the mesh
ratio. Both are admissible for a ratio at most n^(65/32000000). -/
theorem payment (M J a : Ω → W → ℝ) (C U : Ω → ℝ)
    (hl : ∀ o ∈ A.ν.support, ∀ w, 0 ≤ M o w)
    (hm : ∀ o ∈ A.ν.support, ∀ w, 0 < a o w ∧ a o w ≤ s.p 199)
    (hc : ∀ o ∈ A.ν.support, 0 ≤ C o)
    (hs : ∀ o ∈ A.ν.support, ∀ w, E.p w * (M o w + E.L o w / a o w) ≤ 8 * C o * J o w)
    (hw : ∀ o ∈ A.ν.support, ∑ w, J o w ≤ U o * A.B o)
    (hu : ∀ o ∈ A.ν.support, 8 * C o * U o ≤ s.p 1) :
    E.plan.Payment 200 := by
  intro o ho
  have ht : ∑ w, E.p w * (M o w + E.L o w / a o w) ≤ s.p 1 * A.B o := by
    refine (sum_le_sum fun w _ => hs o ho w).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hw o ho) (mul_nonneg (by norm_num) (hc o ho))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hu o ho) (A.nonneg o ho)
  change ∑ w, E.p w * E.L o w ≤ _
  calc
    _ ≤ s.p 199 * ∑ w, E.p w * (M o w + E.L o w / a o w) := by
      rw [mul_sum]
      refine sum_le_sum fun w _ => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (E.valid w).1
      exact (mul_div_cancel₀ (E.L o w) (hm o ho w).1.ne').symm.le.trans
        (mul_le_mul (hm o ho w).2 (le_add_of_nonneg_left (hl o ho w))
          (div_nonneg (E.cap o w) (hm o ho w).1.le) (s.nn _))
    _ ≤ s.p 199 * (s.p 1 * A.B o) := mul_le_mul_of_nonneg_left ht (s.nn _)
    _ = _ := by rw [← mul_assoc,s.mul]; rfl

end Execution
end
end SFM.BaseField
