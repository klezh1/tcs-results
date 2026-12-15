module

public import SFM.InternalPriceCandidate

/-!
# The null exchange experiment for the reference order

There are no moves. The second reading emits the zero vector with
certainty and requires neither a query nor a random bit. The allowance
of one permits its inclusion in the ordinary positive-cost menu.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels FiniteMenu MeasuredSample Slab SlabSlack
open scoped Classical
noncomputable section

variable {α ι σ β Ω J : Type}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}

def inactive (_ : Ω) : Batch α Empty where
  sites := Empty.elim
  weights := ⟨Empty.elim, fun j => Empty.elim j, by simp⟩
  scalar := Empty.elim

variable {n : ℕ} (P : Global n)
  (H : Family D r t Ω J) (x : Ω → Input n) (h : List (Finset (Fin n)))

def inactive_reader : Reader P x h (exchange H inactive) 1 0 where
  policy := .output none
  outcome o _ g := by
    rw [Fintype.sum_option]
    simp [FiniteMenu.Simulation.payoff, exchange, Batch.prob, Weights.prob]
  price := exchange_printed P H inactive (fun o => (x o).val) Empty.elim
    (fun j => Empty.elim j) (fun j => Empty.elim j) (fun _ _ j => Empty.elim j)

end
end SFM.InternalPrice
