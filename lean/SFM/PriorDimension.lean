module

public import SFM.PriorGuards

/-!
# Pathwise and average counts before the first failed check
-/

@[expose] public section
namespace SFM.Prior
open Finset Kernels Movement
open scoped Classical
noncomputable section

variable {Ω Code Q A R Y ι B σ : Type} {S : List Q → Type}
    [Fintype B] [Fintype ι] {T t : ℕ}
    (P : Problem Ω Code Q A R Y S) (π : Law Ω ι) (F : Rule ι Q R Y B σ S) (z : σ)

namespace Rule
open Budget

variable (select : State ι Q σ → Prop) (dim : State ι Q σ → ℕ)

def balance (l : List (Letter R B)) : ℝ :=
  if F.clean P π z l then (dim (F.read P π z l) : ℝ) else 0

/-- A selected action spends one dimension if it succeeds.
A failure retires all remaining dimensions. -/
def spends (T : ℕ) : Prop :=
  ∀ l : List (Letter R B), l.length < T → F.clean P π z l →
    (F.read P π z l).positive → ∀ e : Letter R B,
    (F.read P π z (l ++ [e])).positive →
    (if select (F.read P π z l) then 1 else 0) +
      (if (F.step (F.read P π z l)).action.keep e then
        dim (F.read P π z (l ++ [e])) else 0) ≤ dim (F.read P π z l)

theorem decrease (hs : F.spends P π z select dim T)
    (l : List (Letter R B)) (ht : l.length < T)
    (hu : (F.read P π z l).positive) (e : Letter R B)
    (hv : (F.read P π z (l ++ [e])).positive) :
    flag (F.attempt P π z select) l ≤
      F.balance P π z dim l - F.balance P π z dim (l ++ [e]) := by
  have he : F.clean P π z (l ++ [e]) ↔ F.clean P π z l ∧
      (F.step (F.read P π z l)).action.keep e := F.passes_snoc P π z l e
  rw [le_sub_iff_add_le]
  by_cases h : F.clean P π z l
  · have hd := hs l ht h hu e hv
    simp only [flag, attempt, balance, he, h, true_and, ite_true]
    split_ifs at hd ⊢ <;> exact_mod_cast hd
  · simp [flag, attempt, balance, he, h]

variable [Fintype R]

theorem attempts_le (hs : F.spends P π z select dim T) (w : Point ι R B T)
    (hw : 0 < (F.distribution P π z T).p w) :
    (∑ t ∈ range T, flag (fun a : Point ι R B T =>
      F.attempt P π z select ((List.ofFn a.2).take t)) w) ≤
        (dim (State.initial π z) : ℝ) := by
  let L := List.ofFn w.2
  let b (t : ℕ) := F.balance P π z dim (L.take t)
  have hnn : 0 ≤ b T := by
    unfold b balance
    split <;> positivity
  have h0 : b 0 = dim (State.initial π z) := by
    change F.balance P π z dim [] = _
    unfold balance
    split
    · rfl
    · rename_i hx
      exact False.elim (hx trivial)
  refine le_trans (b := ∑ t ∈ range T, (b t - b (t+1))) (sum_le_sum ?_) ?_
  · intro t ht
    have ht' := mem_range.mp ht
    have he : t < L.length := by simpa [L] using ht'
    have hp : (F.read P π z (L.take (t+1))).positive := F.read_positive P π z w ht' hw
    unfold b
    rw [List.take_succ_eq_append_getElem he] at hp ⊢
    apply F.decrease P π z select dim hs _ _ (F.read_positive P π z w ht'.le hw) _ hp
    rw [List.length_take]
    exact (min_le_left _ _).trans_lt ht'
  · rw [sum_range_sub', h0]
    exact sub_le_self _ hnn

theorem attempt_mean (hs : F.spends P π z select dim T) :
    (∑ t ∈ range T, prob (F.distribution P π z T).p (fun w =>
       F.attempt P π z select ((List.ofFn w.2).take t))) ≤
         (dim (State.initial π z) : ℝ) := by
  let μ := F.distribution P π z T
  unfold prob
  rw [sum_comm]
  simp only [← mul_sum]
  conv_rhs => rw [← avg_const μ (dim (State.initial π z) : ℝ)]
  exact avg_mono μ (fun w hw => F.attempts_le P π z select dim hs w hw)

end Rule
end
end SFM.Prior
