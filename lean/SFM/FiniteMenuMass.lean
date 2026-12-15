module

public import SFM.FiniteMenu
public import Mathlib.Data.Rat.BigOperators

/-!
# Sampling in proportion to measured affine masses

The complete code for one draw uses no new queries. A signal compares the
current mass to the exact sum of all remaining masses. No threshold on a
previously rounded observation is used. If the total is zero every ratio
is invalid and the output is none. The proof checks every payoff, so
a later operation may depend on the chosen index.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels
open scoped Classical
noncomputable section

variable {Q ι : Type} {h : List Q} {F : Finset (Form Q)}

def totalForm (f : ι → Form Q) (s : Finset ι) : Form Q :=
  ⟨∑ i ∈ s, (f i).constant, fun q => ∑ i ∈ s, (f i).coeff q⟩

theorem eval_total [Fintype Q] (f : ι → Form Q) (s : Finset ι) (x : Q → ℝ) :
    (totalForm f s).eval x = ∑ i ∈ s, (f i).eval x := by
  simp only [Form.eval, totalForm, Rat.cast_sum, sum_mul, sum_add_distrib]
  rw [sum_comm]

theorem total_supported {f : ι → Form Q} (hs : ∀ i, (f i).Supported h)
    (s : Finset ι) : (totalForm f s).Supported h :=
  fun q hq => sum_eq_zero fun i _ => hs i q hq

variable [Fintype ι]

/-- All possible remaining sums, including repetitions of the same form
on different indices. The order of presentation need not be fixed. -/
def masses (f : ι → Form Q) := listForms f ∪ listForms (totalForm f)

theorem mass_mem {f : ι → Form Q} (hf : masses f ⊆ F) (i : ι) : f i ∈ F :=
  hf (mem_union_left _ (mem_listForms _ i))

theorem total_mem {f : ι → Form Q} (hf : masses f ⊆ F) (s : Finset ι) :
    totalForm f s ∈ F :=
  hf (mem_union_right _ (mem_listForms _ s))

def sampleList (f : ι → Form Q) (F : Finset (Form Q)) (hf : masses f ⊆ F)
    (hs : ∀ i, (f i).Supported h) : (l : List ι) → (n : ℕ) → l.length ≤ n →
    Policy Q (Menu.Signs ↥F) (Option ι) (menu F).Label h 0 n
  | [], _, _ => .output none
  | _ :: _, 0, he => False.elim (by simp at he)
  | i :: l, n+1, he =>
    .signal (coin (mass_mem hf i) (total_mem hf (i :: l).toFinset)
        (hs i) (total_supported hs _)) fun b =>
      if b then .output (some i)
      else sampleList f F hf hs l n (Nat.le_of_succ_le_succ he)

def sample (f : ι → Form Q) (F : Finset (Form Q)) (hf : masses f ⊆ F)
    (hs : ∀ i, (f i).Supported h) :
    Policy Q (Menu.Signs ↥F) (Option ι) (menu F).Label h 0 (Fintype.card ι) :=
  sampleList f F hf hs univ.toList _ (by simp)

variable [Fintype Q]

private theorem remaining {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : ℝ) (hp : p =
      if 0 ≤ a ∧ 0 < a + b ∧ a ≤ a + b then a / (a + b) else 0)
    (w z : ℝ) (hz : b * v = z) (hv : b = 0 → v = w) :
    (a + b) * (p * u + (1 - p) * v) = a * u + z ∧
    (a + b = 0 → p * u + (1 - p) * v = w) := by
  by_cases h : 0 < a + b
  · rw [ite_eq_left ⟨ha,h,le_add_of_nonneg_right hb⟩] at hp
    have h₀ : (a + b) * p = a := by rw [hp, mul_div_cancel₀ _ h.ne']
    have h₁ : (a + b) * (1-p) = b := by rw [mul_sub, mul_one, h₀, add_sub_cancel_left]
    rw [mul_add, ← mul_assoc, ← mul_assoc, h₀, h₁, hz]
    exact ⟨rfl, fun he => False.elim (h.ne' he)⟩
  · have e₀ : a = 0 := by linarith
    have e₁ : b = 0 := by linarith
    simp [hp, e₀, e₁, hv e₁, ← hz]

theorem sampleList_law (f : ι → Form Q) (F : Finset (Form Q)) (hf : masses f ⊆ F)
    (hs : ∀ i, (f i).Supported h) (x : Q → ℝ) (hx : ∀ i, 0 ≤ (f i).eval x)
    (g : Option ι → ℝ) (l : List ι) (hl : l.Nodup) (n : ℕ) (he : l.length ≤ n) :
    let z := Simulation.payoff (menu F) x g (sampleList f F hf hs l n he)
    (∑ i ∈ l.toFinset, (f i).eval x) * z =
      (∑ i ∈ l.toFinset, (f i).eval x * g (some i)) ∧
    ((∑ i ∈ l.toFinset, (f i).eval x) = 0 → z = g none) := by
  induction l generalizing n with
  | nil => simp [sampleList, Simulation.payoff]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hi' : i ∉ l.toFinset := by simpa using hi
    cases n with
    | zero => simp at he
    | succ n =>
      obtain ⟨hz, hv⟩ := ih hl n (Nat.le_of_succ_le_succ he)
      simp only [sampleList, Simulation.payoff, mix, ite_true, Bool.false_eq_true, ite_false,
        List.toFinset_cons, sum_insert hi']
      refine remaining (hx i) (sum_nonneg (fun i _ => hx i)) _ ?_ _ _ hz hv
      simp only [menu, coin, Ratio.prob, eval_total, sum_insert hi']

/-- Distribution of one measured choice, including zero coordinates and
the all-zero case. The size index of sample is its hard signal cap. -/
theorem sample_payoff (f : ι → Form Q) (F : Finset (Form Q)) (hf : masses f ⊆ F)
    (hs : ∀ i, (f i).Supported h) (x : Q → ℝ) (hx : ∀ i, 0 ≤ (f i).eval x)
    (g : Option ι → ℝ) :
    Simulation.payoff (menu F) x g (sample f F hf hs) =
      if 0 < ∑ i, (f i).eval x then
        (∑ i, (f i).eval x * g (some i)) / (∑ i, (f i).eval x)
      else g none := by
  have he := sampleList_law f F hf hs x hx g univ.toList
    (nodup_toList _) (Fintype.card ι) (by simp)
  simp only [toList_toFinset] at he
  split
  · next hp =>
    rw [eq_div_iff hp.ne', mul_comm]
    exact he.1
  · next hn =>
    exact he.2 (le_antisymm (le_of_not_gt hn) (sum_nonneg fun i _ => hx i))

end
end SFM.FiniteMenu
