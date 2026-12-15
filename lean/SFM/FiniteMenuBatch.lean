module

public import SFM.FiniteMenuJoint

/-!
# One common public draw for a family of tests

The input to a batch is an indexed family of finite laws. Their
individual guarantees may refer to hidden tables. Their common draw
is the same on the entire retained support. Zero-weight outcomes are
discarded before coding, so the decoder of every letter is usable.
-/

@[expose] public section
namespace SFM.FiniteMenu
open Finset SlabSlack Parameters
open scoped Classical
noncomputable section

structure Batch (n : ℕ) (I Ω : Type) (K : ℕ) (ν : SlabSlack.Law Ω) where
  law : I → Resample.Law (Fin K)
  failure : I → Fin K → Ω → Prop
  rate : ∀ i, ∀ o ∈ ν.support,
    (∑ j, (law i).p j * (if failure i j o then 1 else 0)) ≤ error n

namespace Batch

variable {n K k : ℕ} {I J Ω : Type} {ν : SlabSlack.Law Ω}
    (P : Batch n I Ω K ν) (Q : Batch n J Ω K ν)

def pair : Batch n (I ⊕ J) Ω K ν where
  law := Sum.elim P.law Q.law
  failure := Sum.elim P.failure Q.failure
  rate i := by cases i with
    | inl a => exact P.rate a
    | inr b => exact Q.rate b

def bad (a : I → Fin K) (o : Ω) := ∃ i, P.failure i (a i) o

theorem safe {a : I → Fin K} {o : Ω} (h : ¬P.bad a o) (i : I) :
    ¬P.failure i (a i) o := fun e => h ⟨i,e⟩

theorem pair_bad (a : I ⊕ J → Fin K) (o : Ω) :
    (P.pair Q).bad a o ↔ P.bad (a ∘ Sum.inl) o ∨ Q.bad (a ∘ Sum.inr) o := by
  constructor
  · rintro ⟨i,hi⟩
    cases i with
    | inl i => exact Or.inl ⟨i,hi⟩
    | inr i => exact Or.inr ⟨i,hi⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨.inl i,hi⟩
    · exact ⟨.inr i,hi⟩

def positive (μ : Resample.Law (Fin K)) : Law (Fin K) where
  support := univ.filter fun i => 0 < μ.p i
  prob := μ.p
  nonneg i _ := μ.nonneg i
  mass := by
    rw [sum_filter]
    refine (sum_congr rfl (fun i _ => ?_)).trans μ.total
    split
    · rfl
    · exact le_antisymm (μ.nonneg i) (le_of_not_gt ‹_›)

theorem positive_mean (μ : Resample.Law (Fin K)) (v : Fin K → ℝ) :
    (positive μ).mean v = ∑ i, μ.p i * v i := by
  rw [Law.mean,positive,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  · rfl
  · rw [le_antisymm (le_of_not_gt ‹_›) (μ.nonneg i),zero_mul]

variable [Fintype I]

def joint := Joint.product fun i => positive (P.law i)

theorem extent : P.joint.support.card ≤ K ^ Fintype.card I :=
  Joint.card _ (fun _ => (card_le_univ _).trans (Fintype.card_fin K).le)

theorem joint_rate (o : Ω) (ho : o ∈ ν.support) :
    P.joint.mean (fun a => if P.bad a o then 1 else 0) ≤ Fintype.card I * error n := by
  have he : (fun t => if P.bad t o then (1:ℝ) else 0) =
      (fun t => if ∃ i, P.failure i (t i) o then (1:ℝ) else 0) := by
    funext t
    by_cases ht : ∃ i, P.failure i (t i) o <;> simp [bad,ht]
  rw [he]
  refine (Joint.alarm (fun i => positive (P.law i)) (fun i j => P.failure i j o)
    (fun _ => error n) ?_).trans_eq ?_
  · intro i
    rw [positive_mean]
    exact P.rate i o ho
  · rw [sum_const,card_univ,nsmul_eq_mul]

def draw (hk : K ^ Fintype.card I ≤ k) : Lottery P.joint k :=
  Lottery.ofBound _ (P.extent.trans hk)

theorem draw_positive (hk : K ^ Fintype.card I ≤ k) (j : Fin k) (i : I) :
    0 < (P.law i).p ((P.draw hk).decode j i) :=
  (mem_filter.mp (Joint.supported _ ((P.draw hk).decode_mem j) i)).2

theorem draw_rate (hk : K ^ Fintype.card I ≤ k) (o : Ω) (ho : o ∈ ν.support) :
    (∑ j, (P.draw hk).law.p j * (if P.bad ((P.draw hk).decode j) o then 1 else 0)) ≤
      Fintype.card I * error n :=
  ((P.draw hk).mean (fun a => if P.bad a o then 1 else 0)).trans_le (P.joint_rate o ho)

end Batch
end
end SFM.FiniteMenu
