module

public import SFM.InternalPricePilotBook
public import SFM.InternalPricePilotTariff

/-!
# The window and pass lottery

The unnormalized weight of a cut is its activation probability
times the volume of the whole cut. One cap, the expected bill
divided by the public length floor, covers every pass. The resulting
sampler realizes the constant-length tariff without listing all sites.
-/

@[expose] public section
namespace SFM.InternalPrice.PilotRoute
open Finset SlabSlack
open scoped Classical
noncomputable section

structure Setup (α ι W : Type) where
  window : W → Book α ι
  p : W → ℝ
  d : ℝ
  K : ℕ
  pos : 0 < d
  prob : ∀ w, 0 ≤ p w ∧ p w ≤ 1
  legal : ∀ w, (window w).Valid d K

namespace Setup
variable {α ι W : Type} (S : Setup α ι W)
  [Fintype W] [DecidableEq α] (A : ι → Finset α)
  (f : Finset α → ℝ) (g : Option (Key α ι) → ℝ)

abbrev Address := Σ w : W, (S.window w).Address

def readAt (j : S.Address) := (S.window j.1).atCut j.2

def weight (j : S.Address) := S.p j.1 * (S.readAt j).volume A f
def total := ∑ w, S.p w * (S.window w).bill A f
def scalar := S.total A f / S.d

omit [Fintype W] [DecidableEq α] in
theorem valid (j : S.Address) : (S.readAt j).Valid := Book.valid (S.legal j.1) j.2

omit [DecidableEq α] in
theorem count : Fintype.card S.Address ≤ (∑ w, (S.window w).acts.length) * (S.K * 2) := by
  rw [Fintype.card_sigma, sum_mul]
  exact sum_le_sum fun w _ => Book.count (S.legal w)

variable (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hf : IsSubmodular f)
include ha hf

omit [Fintype W] in
theorem nn (j : S.Address) : 0 ≤ S.weight A f j :=
  mul_nonneg (S.prob j.1).1 ((S.readAt j).nonneg A f ha hf)

theorem budget : ∑ j, S.weight A f j ≤ S.scalar A f := by
  rw [scalar,le_div_iff₀ S.pos,Fintype.sum_sigma,sum_mul,total]
  apply sum_le_sum
  intro w _
  change (∑ j : (S.window w).Address, S.p w * _) * S.d ≤ _
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Book.bound A f (S.legal w) ha hf) (S.prob w).1

def odds : Weights S.Address :=
  Weights.relative (S.weight A f) (S.scalar A f) (S.nn A f ha hf) (S.budget A f ha hf)

variable [DecidableEq ι] [Fintype ι]

def reward : Option S.Address → ℝ
  | none => g none
  | some j => (S.readAt j).mean A f g

theorem expectation :
    ∑ j, (S.odds A f ha hf).prob j * S.reward A f g j =
      g none + (∑ w, S.p w * credit A f g ((S.window w).route A)) / S.scalar A f := by
  rw [odds,Weights.relative_payoff,Fintype.sum_sigma]
  refine congrArg (g none + ·) (congrArg (· / S.scalar A f) ?_)
  apply sum_congr rfl
  intro w _
  rw [← Book.earnings A f g (S.legal w) ha hf,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

variable [Fintype α] [DecidableEq W]

theorem law (l : List W) (hl : l.Nodup) (hall : l.toFinset = univ)
    (h : Tariff (site A) f (BaseField.activations S.p S.prob)
      (active l (fun w => (S.window w).route A)) (fun _ => S.d) S.d (S.total A f)) :
    ∑ j, (S.odds A f ha hf).prob j * S.reward A f g j =
      ∑ i, h.batch.weights.prob i * g i := by
  rw [S.expectation A f g ha hf, tariff_payoff A f g _ _ _ _ h hl hall]
  rfl

end Setup
end
end SFM.InternalPrice.PilotRoute
