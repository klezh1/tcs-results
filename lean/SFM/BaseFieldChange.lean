module

public import SFM.BaseFieldOptimal
public import SFM.BaseFieldTieWidth
public import SFM.BaseFieldTieInstall
public import SFM.BaseFieldMerge
import Mathlib.Tactic.Positivity

/-!
# Composition of score-loss and transport estimates

Independent child sorts have exactly additive score changes and
priority changes. Their individual residuals need only be subadditive
with respect to the parent at the original prefixes.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots
noncomputable section

variable {α ι B Z Z' : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {R : Scene α ι B Z} {P : Finset α} {l m l' m' t : List ι} {f : Finset α → ℝ}

def Drop (R : Scene α ι B Z) (f : Finset α → ℝ) (P : Finset α) (l m : List ι) :=
  |R.score f P m - R.score f P l| ≤ 2 * (R.residual f P l - R.residual f P m)

namespace Drop
theorem decreases (h : R.Drop f P l m) : R.residual f P m ≤ R.residual f P l := by
  have hh := (abs_nonneg _).trans h
  linarith only [hh]

theorem join (h : R.Drop f P l m) (k : R.Drop f P m t) : R.Drop f P l t := by
  unfold Drop at *
  exact (abs_sub_le _ (R.score f P m) _).trans (by linarith only [h,k])

theorem append (h : R.Drop f P l l') (k : R.Drop f (P ∪ cover R.atom l) m m')
    (hl : l.Perm l') (hm : m.Perm m') :
    R.Drop f P (l ++ m) (l' ++ m') := by
  have he : R.residual f P (l ++ m) - R.residual f P (l' ++ m') =
      (R.residual f P l - R.residual f P l') +
        (R.residual f (P ∪ cover R.atom l) m - R.residual f (P ∪ cover R.atom l) m') := by
    unfold Scene.residual
    rw [scanWeighted_change _ _ _ _ (fun _ => (hl.append hm).mem_iff),
      scanWeighted_change _ _ _ _ (fun _ => hl.mem_iff),
      scanWeighted_change _ _ _ _ (fun _ => hm.mem_iff)]
    simp only [priceScan,scan_append,← Path.cover_perm R.atom hl]
    ring
  have hs : R.score f P (l' ++ m') - R.score f P (l ++ m) =
      (R.score f P l' - R.score f P l) +
        (R.score f (P ∪ cover R.atom l) m' - R.score f (P ∪ cover R.atom l) m) := by
    simp only [score,priceScan,scan_append,← Path.cover_perm R.atom hl]
    ring
  rw [Drop,he,hs,mul_add]
  exact (abs_add_le _ _).trans (add_le_add h k)

end Drop

variable [Fintype Z'] (W : R.Witness Z')

def tieCoefficient := 8 * (R.K:ℝ) * W.tieRate

def costAt (R : Scene α ι B Z) (d : ℕ) :=
  (d:ℝ) * ((R.keys.length ^ 2 : ℕ) : ℝ) * R.coefficient

def callsAt (R : Scene α ι B Z) (d k : ℕ) :=
  (d+1) * k * (1 + R.keys.length ^ 2)

/-- A common comparison list independent of the oracle table. -/
def Sorted (W : R.Witness Z') (P : Finset α) (l : List ι) (d k : ℕ) :=
  ∃ a : List (Instruction α ι), R.Ready a ∧ Ledger R.atom P l (R.sorted l) a ∧
    a.length ≤ R.callsAt d k ∧ ∀ f, IsSubmodular f →
      R.Drop f P l (R.sorted l) ∧
      bill R.atom f a ≤ tieCoefficient W * W.J f P l + R.costAt d * R.residual f P l

theorem costAt_nn (R : Scene α ι B Z) (d : ℕ) : 0 ≤ R.costAt d :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) R.coefficient_nn

theorem tieCoefficient_nn [Nonempty Z'] : 0 ≤ tieCoefficient W :=
  mul_nonneg (by positivity) W.tieRate_pos.le

theorem callsAt_succ (R : Scene α ι B Z) (d i j : ℕ) (h : 0 < i+j) :
    R.callsAt d i + R.callsAt d j + R.keys.length ^ 2 ≤ R.callsAt (d+1) (i+j) := by
  have hh := Nat.mul_le_mul_right (1 + R.keys.length ^ 2) (show 1 ≤ i+j from h)
  unfold callsAt
  nlinarith only [hh]

variable [Nonempty Z] [Nonempty Z']

omit [Nonempty Z] in
theorem sorted_empty (P : Finset α) (d k : ℕ) :
    Sorted W P [] d k := by
  have h : R.sorted [] = [] := (List.Perm.nil_eq (R.sorted_perm [])).symm
  refine ⟨[],.empty,by rw [h]; exact .idle,Nat.zero_le _,?_⟩
  intro f hf
  have hs : R.Segment P [] := ⟨.nil,by simp [cover],Nat.zero_le _,by simp⟩
  rw [h]
  refine ⟨by simp [Drop],?_⟩
  simp only [bill,List.map_nil,List.sum_nil]
  exact add_nonneg (mul_nonneg (tieCoefficient_nn W) (hs.J_nn W hf .nil))
    (mul_nonneg (R.costAt_nn d) (hs.residual_nn hf))

theorem sorted_tie (h : R.Segment P l) (hs : R.Stock) (hn : l ≠ [])
    (ht : R.Tied l) (d : ℕ) : Sorted W P l d 1 := by
  have hp := R.sorted_perm l
  obtain ⟨I,hi,hl,hc⟩ := install_individual h hs hn hp
  refine ⟨[I],hi,hl,?_,?_⟩
  · rw [List.length_singleton,callsAt]
    exact Nat.succ_le_of_lt (by positivity)
  intro f hf
  refine ⟨?_,?_⟩
  · rw [Drop,ht.ordered.equal (ht.perm hp).ordered hp,sub_self,abs_zero]
    exact mul_nonneg zero_le_two (sub_nonneg.mpr (h.optimal hf))
  · simp only [bill,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (R.costAt_nn d) (h.residual_nn hf))
    rw [tieCoefficient,mul_assoc]
    exact (hc f).trans (mul_le_mul_of_nonneg_left (ht.diameter_bound W hf) (by positivity))

end
end SFM.BaseField.Scene
