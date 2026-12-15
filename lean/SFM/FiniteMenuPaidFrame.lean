module

public import SFM.FiniteMenuPaid

/-!
# Live scale and family ratios from the paid measurements

The two initial sums contain the correction and transport costs. The
two slab sums are assembled from the recorded widths and endpoint costs.
The family probabilities may use a common denominator. The sign tests
then compare the same rescaling of the numerator and denominator.
-/

@[expose] public section
namespace SFM.LiveProgress.Frame
open Finset Kernels FiniteMenu FiniteMenu.Catalogue Slab
open scoped Classical
noncomputable section

variable {n : ℕ} {α ι σ β Ω W : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}
  {A : Frame D r t Ω} {P : Global n} {f : Ω → Addr n → ℝ} {l : List (Addr n)}

/-- No real number depending on the unknown oracle enters the stock of
coefficients. Each term is represented by a single supported affine form. -/
structure PaidTerms (A : Frame D r t Ω) (P : Global n) (f : Ω → Addr n → ℝ)
    (l : List (Addr n)) : Prop where
  count : Fintype.card σ ≤ P.bound
  w : Listed P.numbers t.w
  g : Listed P.numbers t.g₀
  k : Listed P.numbers t.κ
  B : Reply.Paid (ν := A.ν) (f := f) (l := l) P.sums A.B
  M : Reply.Paid (ν := A.ν) (f := f) (l := l) P.sums A.M
  L : ∀ i, Reply.Paid (ν := A.ν) (f := f) (l := l) P.measured (fun o => (A.V o).L i)
  E : ∀ i, Reply.Paid (ν := A.ν) (f := f) (l := l) P.measured
    (fun o => (A.V o).endpointCost i)

namespace PaidTerms
variable (H : A.PaidTerms P f l)

include H in
theorem theta : Reply.Paid (ν := A.ν) (f := f) (l := l) (expand P.sums P.numbers 2) A.θ := by
  have hL : Reply.Paid (ν := A.ν) (f := f) (l := l) P.sums
      (fun o => ∑ i, t.w * (A.V o).L i) :=
    Reply.Paid.weighted H.L (w := fun _ => t.w) (fun _ => H.w) P.listed_zero H.count
  have hE : Reply.Paid (ν := A.ν) (f := f) (l := l) P.sums
      (fun o => ∑ i, t.g₀ * (A.V o).endpointCost i) :=
    Reply.Paid.weighted H.E (w := fun _ => t.g₀) (fun _ => H.g) P.listed_zero H.count
  have h₁ := H.B.add hL P.listed_one
  have h₂ := hE.combine H.M P.listed_one H.k
  apply (h₁.add h₂ P.listed_one).congr
  intro o _
  simp only [Frame.θ, Visit.theta, mul_sum, one_mul, add_assoc]

include H in
theorem common (h : 2 ≤ P.bound) (v : Reply A.ν f P.target l) : A.CommonSign :=
  Frame.common_sign v (H.theta.mono ((expand_mono _ _ h).trans P.aggregate_in))

include H in
theorem scaled (h : 3 ≤ P.bound) {c : ℝ} (hc : Listed P.numbers c) :
    Reply.Paid (ν := A.ν) (f := f) (l := l) P.aggregate (fun o => c * A.θ o) :=
  (H.theta.scale hc P.listed_zero).mono (expand_mono P.sums P.numbers h)

end PaidTerms

namespace Windows
variable [Fintype W] (B : A.Windows W)

theorem paid_weighted {c : ℝ} (hW : Fintype.card W ≤ P.bound)
    (hw : ∀ i, Listed P.numbers (c * B.prob i))
    (hm : ∀ i, Reply.Paid (ν := A.ν) (f := f) (l := l) P.measured (B.mass i)) :
    Reply.Paid (ν := A.ν) (f := f) (l := l) P.sums (fun o => c * B.weighted o) := by
  apply (Reply.Paid.weighted hm (w := fun i => c * B.prob i) hw P.listed_zero hW).congr
  intro o _
  simp only [weighted, mul_sum, mul_assoc]

theorem measured_grid {s : Budget.Scale} (hn : s.n = n)
    (v : Reply A.ν f P.target l) (H : A.PaidTerms P f l) (h : 3 ≤ P.bound)
    {c : ℝ} (hc : 0 < c) (hlc : Listed P.numbers c) (hW : Fintype.card W ≤ P.bound)
    (hw : ∀ i, Listed P.numbers (c * B.prob i))
    (hm : ∀ i, Reply.Paid (ν := A.ν) (f := f) (l := l) P.measured (B.mass i))
    (hl : ∀ o ∈ A.ν.support, 0 ≤ B.weighted o)
    (hu : ∀ o ∈ A.ν.support, B.weighted o ≤ s.n ^ 10 * A.θ o) : B.Grid s :=
  B.from_reply v hn (P.all_grids (Subset.refl _)) hc
    ((B.paid_weighted hW hw hm).mono P.sums_in) (H.scaled h hlc) hl hu

end Windows
end
end SFM.LiveProgress.Frame
