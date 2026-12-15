module

public import SFM.PriorStep
public import SFM.SlabTilt

/-!
# A common finite alphabet for public lotteries

A finite-support law may live on an infinite space, such as real thresholds
with a discrete phase. Encode the support into an arbitrary larger finite
alphabet. Unused letters have zero probability. The decoder always returns
a supported point, even on an impossible branch. This gives a draw action
with zero queries, zero ratio coins and the exact mean of any signed payoff.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels
open scoped Classical
noncomputable section

variable {X : Type*} {K : ℕ}

structure Lottery (μ : SlabSlack.Law X) (K : ℕ) where
  encode : ↥μ.support ↪ Fin K
  output : Fin K → ↥μ.support
  left : Function.LeftInverse output encode

namespace Lottery
variable {μ : SlabSlack.Law X}

theorem supported (μ : SlabSlack.Law X) : μ.support.Nonempty := by
  by_contra hn
  have e := μ.mass
  rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at e
  exact zero_ne_one e

def ofBound (μ : SlabSlack.Law X) (hk : μ.support.card ≤ K) : Lottery μ K :=
  let e : ↥μ.support ↪ Fin K :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hk))
  let : Nonempty ↥μ.support := (supported μ).to_subtype
  ⟨e, Function.invFun e, Function.leftInverse_invFun e.injective⟩

variable (L : Lottery μ K)

def decode (i : Fin K) : X := L.output i

theorem decode_mem (i : Fin K) : L.decode i ∈ μ.support := (L.output i).property

@[simp] theorem decode_encode (x : ↥μ.support) : L.decode (L.encode x) = x.val := by
  rw [decode, L.left]

def weight (i : Fin K) := ∑ x : ↥μ.support, if L.encode x = i then μ.prob x else 0

theorem nonneg (i : Fin K) : 0 ≤ L.weight i := by
  refine sum_nonneg fun x _ => ?_
  split
  · exact μ.nonneg x x.property
  · exact le_rfl

theorem sum_weight (f : Fin K → ℝ) :
    ∑ i, L.weight i * f i = ∑ x : ↥μ.support, μ.prob x * f (L.encode x) := by
  simp only [weight, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => Fintype.sum_ite_eq _ _

def law : Resample.Law (Fin K) where
  p := L.weight
  nonneg := L.nonneg
  total := by
    have e := L.sum_weight (fun _ => 1)
    simp only [mul_one] at e
    exact e.trans ((sum_coe_sort μ.support μ.prob).trans μ.mass)

@[simp] theorem law_encode (x : ↥μ.support) : L.law.p (L.encode x) = μ.prob x := by
  simp [law, weight, L.encode.injective.eq_iff]

theorem encoded_of_pos {i : Fin K} (hi : 0 < L.law.p i) : L.encode (L.output i) = i := by
  by_contra hn
  have hz : L.weight i = 0 := by
    refine sum_eq_zero fun x _ => ite_eq_right (fun h => hn ?_)
    rw [← h, L.left]
  exact hi.ne' hz

theorem law_pos {i : Fin K} (hi : 0 < L.law.p i) : 0 < μ.prob (L.decode i) := by
  rw [decode, ← L.law_encode (L.output i), L.encoded_of_pos hi]
  exact hi

/-- No sign, boundedness or monotonicity assumption on the continuation. -/
theorem mean (f : X → ℝ) : ∑ i, L.law.p i * f (L.decode i) = μ.mean f := by
  rw [show (∑ i, L.law.p i * f (L.decode i)) = _ from L.sum_weight (fun i => f (L.decode i))]
  simp only [decode_encode]
  exact sum_coe_sort μ.support (fun x => μ.prob x * f x)

theorem compare {f g : X → ℝ} (h : ∀ x ∈ μ.support, 0 < μ.prob x → f x ≤ g x) :
    (∑ i, L.law.p i * f (L.decode i)) ≤ μ.mean g := by
  rw [← L.mean]
  refine sum_le_sum fun i _ => ?_
  rcases (L.law.nonneg i).eq_or_lt with hi | hi
  · simp [← hi]
  exact mul_le_mul_of_nonneg_left (h _ (L.decode_mem i) (L.law_pos hi)) hi.le

variable {Q Ω Code A R Y ι : Type} {S : List Q → Type} {h : List Q}

def action : Prior.Action ι Q (Fin K) S h := .draw L.law

theorem cost :
    (L.action (ι := ι) (S := S) (h := h)).paid = h ∧
    (L.action (ι := ι) (S := S) (h := h)).calls = 0 ∧
    (L.action (ι := ι) (S := S) (h := h)).coins = 0 := ⟨rfl,rfl,rfl⟩

/-- The actual action retains the identity even when its continuation
on unsupported letters is arbitrary or produces negative utility. -/
theorem actual [Fintype R] (P : Problem Ω Code Q A R Y S) (x : ι → Ω) (d : ℕ) (j : ι)
    (g : Prior.Letter R (Fin K) → ℝ) (f : X → ℝ)
    (hg : ∀ i, 0 < L.law.p i → g (.inr (.inr i)) = f (L.decode i)) :
    (L.action (h := h)).actual P x d j g = μ.mean f := by
  rw [action, Prior.Action.actual_draw, ← L.mean]
  refine sum_congr rfl fun i _ => ?_
  rcases (L.law.nonneg i).eq_or_lt with hi | hi
  · simp [← hi]
  · rw [hg i hi]

/-- Take a common ceiling across all public instructions. -/
def budget {I : Type*} [Fintype I] (f : I → SlabSlack.Law X) : ℕ :=
  univ.sup fun i => (f i).support.card

def uniform {I : Type*} [Fintype I] (f : I → SlabSlack.Law X) (i : I) :
    Lottery (f i) (budget f) :=
  ofBound _ (le_sup (f := fun j => (f j).support.card) (mem_univ i))

end Lottery
end
end SFM.FiniteMenu
