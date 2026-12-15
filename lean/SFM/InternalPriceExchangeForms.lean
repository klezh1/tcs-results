module

public import SFM.InternalPriceReferenceForms

/-!
# Printing an exchange with a common site price

One supported scalar is specified per site. The output index chooses a
site and two endpoints. The two contributions are masked separately,
allowing equal labels, either endpoint outside treatment and either
kind of null outcome.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels FiniteMenu Slab SlabSlack
open scoped Classical
noncomputable section

variable {Q β K : Type} [DecidableEq β]

def atIndex (a : Form Q) (x i : β) :=
  if i = x then a else FiniteMenu.const 0

def exchangeForm (a : K → Form Q) (S : Finset β) : Exchange K β → β → Form Q
  | some (j, some (x,y)) => fun i =>
      if i ∈ S then minus (atIndex (a j) x i) (atIndex (a j) y i) else FiniteMenu.const 0
  | _ => fun _ => FiniteMenu.const 0

theorem eval_atIndex [Fintype Q] (a : Form Q) (x i : β) (f : Q → ℝ) :
    (atIndex a x i).eval f = if i = x then a.eval f else 0 := by
  by_cases h : i = x <;> simp [h, atIndex]

variable {n : ℕ} (P : Global n)
  {γ ι σ Ω J : Type} [Fintype β] [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype K]
  [LinearOrder γ] {r : β ↪ γ} {D : Layout β ι σ} {s : Scale ι}
  {h : List (Finset (Fin n))}
  (H : Family D r s Ω J) (B : Ω → Batch β K) (x : Ω → Finset (Fin n) → ℝ)

omit [Fintype β] in
theorem atIndex_in {a : Form (Finset (Fin n))} (ha : a ∈ P.sums) (x i : β) :
    atIndex a x i ∈ P.sums := by
  unfold atIndex
  split
  · exact ha
  · exact P.measured_sums P.zero_in

omit [Fintype β] in
theorem atIndex_paid {a : Form (Finset (Fin n))} (ha : a.Supported h) (x i : β) :
    (atIndex a x i).Supported h := by
  unfold atIndex
  split
  · exact ha
  · exact const_supported _

def exchange_printed
    (a : K → Form (Finset (Fin n))) (ha : ∀ j, a j ∈ P.sums)
    (hs : ∀ j, (a j).Supported h)
    (he : ∀ o ∈ H.ν.support, ∀ j, (a j).eval (x o) = (B o).scalar j) :
    Printed P.aggregate h x (exchange H B) where
  value := exchangeForm a D.treated
  listed u i := by
    rcases u with _ | ⟨j, _ | ⟨y,z⟩⟩
    · exact aggregate_zero P
    · exact aggregate_zero P
    · simp only [exchangeForm]
      split
      · exact aggregate_step P (minus_mem (atIndex_in P (ha _) _ _)
          (atIndex_in P (ha _) _ _) P.one P.neg)
      · exact aggregate_zero P
  supported u i := by
    rcases u with _ | ⟨j, _ | ⟨y,z⟩⟩
    · exact const_supported _
    · exact const_supported _
    · simp only [exchangeForm]
      split
      · exact minus_supported (atIndex_paid (hs _) _ _) (atIndex_paid (hs _) _ _)
      · exact const_supported _
  correct o ho u _ i := by
    rcases u with _ | ⟨j, _ | ⟨y,z⟩⟩
    · simp [exchangeForm, exchange, Batch.price]
    · simp [exchangeForm, exchange, Batch.price]
    · by_cases hi : i ∈ D.treated <;>
        simp [exchangeForm, exchange, Batch.price, hi, eval_atIndex, he o ho, signedPair]

end
end SFM.InternalPrice
