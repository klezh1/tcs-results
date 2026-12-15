module

public import SFM.PriceTransportRegister

/-!
# Exterior samples on the current support

A birth record captures the reference prices before adding the optional
activation adjustment. In both forms every leaf has a bounded coefficient
times the actual metric distance. The same sample and scale are used on
the entire retained support.
-/

@[expose] public section
namespace SFM.PriceTransport.Register
open Finset Slab SlabSlack LiveProgress MeasuredSample
open scoped Classical
noncomputable section

variable {α ι σ β Ω J : Type} [Fintype α] [Fintype ι] [Fintype σ]
    [DecidableEq α] [DecidableEq ι] [LinearOrder β]
    {D : Layout α ι σ} {r : α ↪ β} {t : Slab.Scale ι}

structure Source (s : Budget.Scale) (n m : ℕ) (x : Ω → Table (Fin n))
    (hist : History (Fin n)) (V : Frame D r t Ω) where
  d : Draw n ι
  q : ℕ
  b : ℕ
  timed : Timed hist q b (reader (Fin n) (Option ι)) d.payoff
  calls : (q : ℝ) ≤ s.p 1
  bits : b ≤ n^10
  stock : d ∈ birth n m ι
  bound : ∀ o ∈ V.ν.support, ∀ j,
    2 * (|d.coeff (x o) j| * t.cost (d.left (x o) j) (d.right (x o) j)) ≤ V.M o
  bias : ∀ o ∈ V.ν.support,
    (∑ i, |balanced (V.V o).g i - d.mean (x o) i|) ≤ s.p (-640000000) * V.M o

structure Paid (s : Budget.Scale) (n m : ℕ) (x : Ω → Table (Fin n))
    (hist : History (Fin n)) (H : Family D r t Ω J) where
  d : Draw n ι
  q : ℕ
  b : ℕ
  M : Ω → ℝ
  timed : Timed hist q b (reader (Fin n) (Option ι)) d.payoff
  calls : (q : ℝ) ≤ s.p 1
  bits : b ≤ n^49
  stock : d ∈ birth n m ι ∪ ((birth n m ι) ×ˢ (shifts n ι)).image
    (fun ab => ab.1.subtract ab.2)
  allowance : ∀ o ∈ H.ν.support, M o ≤ H.M o + s.p 512 * H.B o
  bound : ∀ o ∈ H.ν.support, ∀ j,
      |d.coeff (x o) j| * t.cost (d.left (x o) j) (d.right (x o) j) ≤ M o
  bias : ∀ o ∈ H.ν.support,
      (∑ i, |H.repPrice o i - d.mean (x o) i|) ≤ s.p (-640000000) * M o

end
end SFM.PriceTransport.Register
