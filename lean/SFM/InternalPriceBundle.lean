module

public import SFM.InternalPriceTests

/-!
# Packaging the internal experiments

Different settings can have different lists of adjacent exchanges and
different recorded tests. This predicate hides those finite index types
while keeping the launch, scalar and potential conditions explicit.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack Movement
open scoped Classical
noncomputable section

variable {α ι σ β Ω J E : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {q : Scale ι}
  (s : Budget.Scale) (T : LiveProgress.Tests E) (H : Family D r q Ω J)

/-- All local hypotheses can be checked before deciding whether any
of the experiments is profitable. -/
inductive InternalTests : Prop where
  | run {V L K : Type*} {Z : L → Type*}
      [Fintype Ω] [Fintype L] [∀ l, Fintype (Z l)] [Fintype V] [Fintype K]
      {π : Resample.Law Ω} {G : Ω → Prop} {X : V → Ω → Bool} {label : α → V}
      {R : Records Ω L Z} {n : ℕ} {b : ℝ} {e₀ e₁ : E}
      (S : Source H s π G X label R n)
      (B₀ : Emission (reference H)) (W : Ω → Batch α K) (B₁ : Emission (exchange H W))
      (F₀ : Experiment S B₀ T b e₀) (F₁ : Experiment S B₁ T b e₁)
      (hb : 0 < b) (route : Ω → J → List K)
      (hr : ∀ o ∈ H.ν.support, ∀ j ∈ H.μ.support,
        Route D.A (W o).sites D.order (H.π o j) (route o j))
      (h : ∀ o ∈ H.ν.support, Balanced (W o) (H.V o).f H.μ (route o))
      (hc : ∀ o ∈ H.ν.support, ∀ j, |(W o).scalar j| ≤ H.R * H.B o) :
      InternalTests

variable {s T H}

theorem InternalTests.edge (W : InternalTests s T H) :
    H.EdgeControl (s.p 32000) (s.p (-31680000)) := by
  cases W with
  | run S _ _ _ _ _ _ _ _ _ _ => exact S.edges

theorem InternalTests.signals (W : InternalTests s T H) (hq : T.quiet s)
    {ext : Signal H.ν (Option ι)}
    (he : Nonempty (ext.Exterior q.cost (H.normalized H.repPrice) H.outsideW
      (1 / s.p 32000 ^ 3))) :
    Nonempty (H.Signals (s.p 32000)) := by
  cases W with
  | run S B₀ W B₁ F₀ F₁ hb route hr h hc =>
    exact S.signals he B₀ W B₁ F₀ F₁ hb hq route hr h hc

end
end SFM.InternalPrice
