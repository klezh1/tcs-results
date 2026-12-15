module

public import SFM.InternalPriceSignedReference

/-!
# Printing a price using forms available at launch

The returned index can select among a menu of supported forms. Which
form will be used need not be known until the end of the physical
test. All signs of its grid cuts are already common within the index.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Kernels FiniteMenu MeasuredSample
open scoped Classical
noncomputable section

variable {Q Ω I K : Type} [Fintype Q] [Fintype K]
  {ν : SlabSlack.Law Ω}

structure Printed (F : Finset (Form Q)) (h : List Q) (x : Ω → Q → ℝ) (d : Draw ν I K) where
  value : K → I → Form Q
  listed : ∀ a i, value a i ∈ F
  supported : ∀ a i, (value a i).Supported h
  correct : ∀ o ∈ ν.support, ∀ a, 0 < d.prob o a → ∀ i, (value a i).eval (x o) = d.price o a i

namespace Printed
variable {F G : Finset (Form Q)} {h : List Q}
  {x : Ω → Q → ℝ} {d : Draw ν I K}
  {W : Type} [Fintype W]

/-- If printed prices and the common denominator are signed on the
launch record, equality of completed indices suffices for each cut.
This uses no assumption on the signs of zero-mass outcomes. -/
theorem shows (A : Printed F h x d) (T : Transcript d W)
    (θ : Ω → ℝ) {n : ℕ} (s : Budget.Scale) (hn : s.n = n) {c : ℝ}
    (hc : c ≤ s.p 32001000)
    (hg : grid F (n ^ 10) (n ^ 202) ⊆ G)
    (hr : ∀ o ∈ ν.support, ∀ u ∈ ν.support, observe G (x o) h = observe G (x u) h)
    (b : Form Q) (hb : b ∈ F) (sb : b.Supported h) (eb : ∀ o ∈ ν.support, b.eval (x o) = θ o) :
    T.Shows θ (Rates.priceGrid s hn hc) := by
  refine T.shows_paid θ s hn hc F G hg x (fun _ => h) (fun _ w => A.value (T.index w))
    b hb eb ?_ ?_
  · intro o ho w hw
    exact ⟨sb, fun i => ⟨A.listed _ i, A.supported _ i, A.correct o ho _ (T.positive ho hw) i⟩⟩
  · intro o ho u hu _ _ _
    exact ⟨hr o ho u hu, rfl⟩

end Printed

variable {n : ℕ} (P : Global n)

theorem aggregate_step : step P.sums P.numbers ⊆ P.aggregate := by
  exact expand_mono P.sums P.numbers (show 1 ≤ P.bound by unfold Global.bound; omega)

theorem aggregate_zero : FiniteMenu.const 0 ∈ P.aggregate :=
  P.sums_in (P.measured_sums P.zero_in)

theorem allowance_sum {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ P.bound)
    (a : σ → Form (Finset (Fin n))) (ha : ∀ j, a j ∈ P.measured) :
    totalForm a univ ∈ P.sums :=
  total_mem (masses_subset (fun i => step_subset P.measured P.numbers (ha i)) hσ) _

end
end SFM.InternalPrice
