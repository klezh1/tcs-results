module

public import SFM.InternalPricePilotPass
public import SFM.BaseFieldPhysical

/-!
# Finite cut addresses for one window

Index a pass by its occurrence in the ledger, its stage and its
direction. The same comparison may occur more than once. Both
occurrences must participate in the lottery.
-/

@[expose] public section
namespace SFM.InternalPrice.PilotRoute
open Finset Interleave PriceTransport BaseField
open scoped Classical
noncomputable section

structure Book (α ι : Type) where
  acts : List (Instruction α ι)
  time : Instruction α ι → ℝ

namespace Book

variable {α ι : Type} (B : Book α ι)
  [DecidableEq α] (A : ι → Finset α)
  (f : Finset α → ℝ) (g : Option (Key α ι) → ℝ)

def instr (i : Fin B.acts.length) := B.acts.get i

def pilot (i : Fin B.acts.length) := (B.instr i).pilot (B.time (B.instr i))

abbrev Address := Σ i : Fin B.acts.length, (B.pilot i).Step

def atCut (j : B.Address) : Cut α ι :=
  cut (B.instr j.1).pre (B.pilot j.1) (B.instr j.1).old (B.instr j.1).newOrder j.2

def route := paths A B.time B.acts

def bill := measuredBill A f B.time B.acts

structure Valid (d : ℝ) (K : ℕ) : Prop where
  distinct : ∀ I ∈ B.acts, I.old.Nodup
  length : ∀ I ∈ B.acts, I.passes ≤ K
  floor : ∀ I ∈ B.acts, ∀ k < (I.pilot (B.time I)).len, d ≤ (I.pilot (B.time I)).radius k

variable {B} {K : ℕ} {d : ℝ} (h : B.Valid d K)
include h

omit [DecidableEq α] in
theorem valid (j : B.Address) : (B.atCut j).Valid :=
  cut_valid _ _ (h.distinct _ (List.get_mem _ _)) (B.instr j.1).perm j.2

omit [DecidableEq α] in
theorem count : Fintype.card B.Address ≤ B.acts.length * (K * 2) := by
  rw [Fintype.card_sigma]
  refine (sum_le_card_nsmul _ _ (K * 2) ?_).trans ?_
  · intro i _
    change Fintype.card (Fin (B.pilot i).len × Bool) ≤ K * 2
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, pilot,
      Instruction.length]
    exact Nat.mul_le_mul_right _ (h.length _ (List.get_mem _ _))
  · simp

omit h [DecidableEq α] in
theorem sum_acts (B : Book α ι) (F : Instruction α ι → ℝ) :
    ∑ i, F (B.instr i) = (B.acts.map F).sum := by
  change ∑ i, (F ∘ B.acts.get) i = _
  rw [← Fin.sum_ofFn, ← List.map_ofFn, List.ofFn_get]

theorem bound (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hf : IsSubmodular f) :
    (∑ j : B.Address, (B.atCut j).volume A f) * d ≤ B.bill A f := by
  rw [Fintype.sum_sigma, sum_mul, bill, measuredBill, ← B.sum_acts]
  refine sum_le_sum fun i _ => cut_bound A (B.instr i).pre (B.pilot i) f (B.instr i).perm ha hf d ?_
  exact h.floor _ (List.get_mem _ _)

variable [DecidableEq ι] [Fintype ι]

omit h [Fintype ι] [DecidableEq ι] in
theorem credit_list (t : Instruction α ι → ℝ) (a : List (Instruction α ι)) :
    credit A f g (paths A t a) =
      (a.map fun I => credit A f g (I.path A (t I))).sum := by
  induction a with
  | nil => simp [paths,credit,fee]
  | cons I a ih =>
    rw [paths, List.flatMap_cons, credit_append, List.map_cons, List.sum_cons]
    exact congrArg (_ + ·) ih

theorem earnings (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hf : IsSubmodular f) :
    ∑ j : B.Address, (B.atCut j).earnings A f g = credit A f g (B.route A) := by
  rw [Fintype.sum_sigma, route, credit_list, ← B.sum_acts]
  apply sum_congr rfl
  intro i _
  have hd : (B.instr i).old.Nodup := h.distinct (B.instr i) (B.acts.get_mem i)
  have he := earnings_eq A (B.instr i).pre (B.pilot i) f g hd (B.instr i).perm ha hf
  exact he

end Book
end
end SFM.InternalPrice.PilotRoute
