module

public import SFM.RepairBatch
public import SFM.FiniteMenuMass
public import SFM.FoldsWindow

/-!
# Purchasing and sampling a profile of measured mixed gaps

Each cell names two masks on a local minor. All measurements take place
on the original table through the address function proj. The normalization
offset of the minor is never needed. Widths are integers relative to one
common mesh, so every measured weight is a rational linear form even if
the mesh itself has irrational width.
-/

@[expose] public section
namespace SFM.Repair

open Finset Kernels FiniteMenu Folds
open scoped Classical
noncomputable section

variable {Q α ι : Type} [DecidableEq α] (proj : Finset α → Q)

def mixed (A B : Finset α) (k : ℕ) : Form Q :=
  ((entry (proj A)).combine (entry (proj B)) 1 1).combine
    ((entry (proj (A ∩ B))).combine (entry (proj (A ∪ B))) 1 1) k (- (k : ℚ))

theorem mixed_eval [Fintype Q] (A B : Finset α) (k : ℕ) (w : Q → ℝ) (off : ℝ) :
    (mixed proj A B k).eval w =
      k * gap (fun U => w (proj U) - off) A B := by
  simp only [mixed, Form.eval_combine, eval_entry, Rat.cast_one, Rat.cast_neg,
    Rat.cast_natCast, gap]
  ring

variable [DecidableEq Q]

def four (A B : Finset α) : Finset Q :=
  {proj A, proj B, proj (A ∩ B), proj (A ∪ B)}

theorem four_card (A B : Finset α) : (four proj A B).card ≤ 4 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) 1)) 1)

theorem mixed_supported {h : List Q} {A B : Finset α}
    (hh : four proj A B ⊆ h.toFinset) (k : ℕ) : (mixed proj A B k).Supported h := by
  have he {y : Q} (hy : y ∈ four proj A B) : (entry y).Supported h :=
    entry_supported (List.mem_toFinset.mp (hh hy))
  exact Form.combine_supported
    (Form.combine_supported (he (by simp [four])) (he (by simp [four])) _ _)
    (Form.combine_supported (he (by simp [four])) (he (by simp [four])) _ _) _ _

variable [Fintype ι] (A B : ι → Finset α) (k : ι → ℕ)

def readings : Finset Q := univ.biUnion fun i => four proj (A i) (B i)

theorem readings_card : (readings proj A B).card ≤ 4 * Fintype.card ι := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (s := univ) (fun i _ => four_card proj (A i) (B i))).trans
  simp [Nat.mul_comm]

theorem readings_cost (h : List Q) :
    (fresh h (readings proj A B)).length ≤ 4 * Fintype.card ι := by
  rw [fresh_length]
  exact (card_le_card sdiff_subset).trans (readings_card proj A B)

def weights (i : ι) : Form Q := mixed proj (A i) (B i) (k i)

theorem readings_paid (h : List Q) (i : ι) :
    (weights proj A B k i).Supported (extend h (readings proj A B)) := by
  apply mixed_supported
  exact (subset_biUnion_of_mem (fun i => four proj (A i) (B i))
    (mem_univ i)).trans (extend_contains _ _)

variable {F : Finset (Form Q)}

omit [DecidableEq Q] in
theorem payoff_buy [Fintype Q] {Y I J : Type} {d H : ℕ} (M : Menu Q I J)
    (x : Q → ℝ) (g : Y → ℝ) (l h : List Q) (r : Menu.Signs I)
    (p : Policy Q (Menu.Signs I) Y M.Label (post l h) d H) :
    Simulation.payoff M x g (buy l h r (fun _ => p)) = Simulation.payoff M x g p := by
  induction l generalizing h r with
  | nil => rfl
  | cons j l ih =>
    rw [buy, Simulation.payoff]
    apply ih

/-- The actual history is extended by the distinct unpaid addresses.
Ratio labels for sampling are then supported. -/
def readAndChoose (h : List Q) (hf : masses (weights proj A B k) ⊆ F) :
    Policy Q (Menu.Signs ↥F) (Option ι) (menu F).Label h
      (0 + (fresh h (readings proj A B)).length) (Fintype.card ι) :=
  buy _ h (fun _ => (false, false)) fun _ =>
    sample _ F hf (readings_paid proj A B k h)

theorem readAndChoose_payoff [Fintype Q] (h : List Q)
    (hf : masses (weights proj A B k) ⊆ F)
    (w : Q → ℝ) (off : ℝ) (hw : IsSubmodular (fun U => w (proj U) - off))
    (g : Option ι → ℝ) :
    let m := fun i => (k i : ℝ) * gap (fun U => w (proj U) - off) (A i) (B i)
    Simulation.payoff (menu F) w g (readAndChoose proj A B k h hf) =
      if 0 < ∑ i, m i then (∑ i, m i * g (some i)) / ∑ i, m i else g none := by
  have he (i : ι) : (weights proj A B k i).eval w =
      k i * gap (fun U => w (proj U) - off) (A i) (B i) :=
    mixed_eval proj _ _ _ w off
  have hn (i : ι) : 0 ≤ (weights proj A B k i).eval w := by
    rw [he i]
    exact mul_nonneg (Nat.cast_nonneg _) (gap_nonneg hw _ _)
  rw [readAndChoose, payoff_buy]
  simpa only [he] using! sample_payoff _ _ hf (readings_paid proj A B k h) w hn g

end
end SFM.Repair
