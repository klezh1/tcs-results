module

public import SFM.FiniteMenuBatch
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Combining adaptive public experiments

A second experiment can depend on the whole first word. The combined
word still takes just one public action. Each bound is pointwise in
the hidden row, so the composition needs no independence assumption.
-/

@[expose] public section
namespace SFM.FiniteMenu
open Finset SlabSlack Parameters
open scoped Classical
noncomputable section

namespace Global

variable {n : ℕ} (M : Global n)

def batchLetters := M.letters ^ (n^50)

theorem batchLetters_pos : 0 < M.batchLetters := pow_pos M.letters_pos _

theorem batchLetters_le (hn : 0 < n) : M.letters ≤ M.batchLetters :=
  Nat.le_self_pow (pow_pos hn _).ne' _

end Global

structure Packet {n : ℕ} (M : Global n) {Ω : Type} (ν : Law Ω) (X : Type)
    (size : ℕ) where
  law : Law X
  bad : X → Ω → Prop
  extent : law.support.card ≤ M.letters ^ size
  rate : ∀ o ∈ ν.support, law.mean (fun a => if bad a o then 1 else 0) ≤
    size * error n

variable {n : ℕ} {M : Global n} {X Ω I : Type} {ν : Law Ω}
  {s t k : ℕ}

def Batch.packet [Fintype I] (P : Batch n I Ω M.letters ν) :
    Packet M ν (I → Fin M.letters) (Fintype.card I) :=
  ⟨P.joint,P.bad,P.extent,P.joint_rate⟩

namespace Packet
variable (P : Packet M ν X s) {Y : X → Type} (Q : ∀ x, Packet M ν (Y x) t)

def chain : Law (Σ x, Y x) where
  support := P.law.support.sigma fun x => (Q x).law.support
  prob z := P.law.prob z.1 * (Q z.1).law.prob z.2
  nonneg z hz := mul_nonneg (P.law.nonneg _ (mem_sigma.mp hz).1)
    ((Q z.1).law.nonneg _ (mem_sigma.mp hz).2)
  mass := by
    rw [sum_sigma]
    simp only [← mul_sum,Law.mass,mul_one]

theorem chain_mean (f : (Σ x, Y x) → ℝ) :
    (P.chain Q).mean f = P.law.mean (fun x => (Q x).law.mean (fun y => f ⟨x,y⟩)) := by
  simp only [Law.mean,chain,sum_sigma,mul_sum,mul_assoc]

theorem chain_size : (P.chain Q).support.card ≤ M.letters ^ (s+t) := by
  rw [chain,card_sigma,pow_add]
  refine (sum_le_sum (fun i _ => (Q i).extent)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ P.extent

def attach : Packet M ν (Σ x, Y x) (s+t) where
  law := P.chain Q
  bad z o := P.bad z.1 o ∨ (Q z.1).bad z.2 o
  extent := P.chain_size Q
  rate o ho := by
    rw [P.chain_mean,Nat.cast_add,add_mul]
    have h (x : X) : (Q x).law.mean
        (fun y => @ite ℝ (P.bad x o ∨ (Q x).bad y o) (Classical.propDecidable _) 1 0) ≤
        (if P.bad x o then 1 else 0) + (t:ℝ)*error n := by
      by_cases he : P.bad x o
      · simp only [he,true_or,ite_true,Law.mean_const]
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (error_nn _))
      · simpa only [he,false_or,ite_false,zero_add] using (Q x).rate o ho
    refine (P.law.mono (fun i _ => h i)).trans ?_
    rw [Law.mean_add,Law.mean_const]
    exact add_le_add_left (P.rate _ ho) _

def draw (hs : s ≤ n^50) (hk : M.batchLetters ≤ k) : Lottery P.law k :=
  Lottery.ofBound _ (P.extent.trans ((Nat.pow_le_pow_right M.letters_pos hs).trans hk))

theorem draw_rate (hs : s ≤ n^50) (hk : M.batchLetters ≤ k) (o : Ω) (ho : o ∈ ν.support) :
    (∑ j, (P.draw hs hk).law.p j * (if P.bad ((P.draw hs hk).decode j) o then 1 else 0)) ≤
      (s:ℝ) * error n :=
  ((P.draw hs hk).mean (fun a => if P.bad a o then 1 else 0)).trans_le (P.rate o ho)

end Packet
end
end SFM.FiniteMenu
