module

public import SFM.InternalPriceTranscript
public import SFM.InternalPriceTelescoping

/-!
# Physical trace tests in the slack estimate

For a retained table the marginal outcome agrees with the price
experiment. The full transcript is the observation used for movement.
The two experiments may therefore have different alphabets and
different adaptive depths.
-/

@[expose] public section
namespace SFM.InternalPrice
open Finset Slab SlabSlack Movement RelativeGain
open scoped Classical
noncomputable section

variable {α ι σ β Ω J E : Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {q : Scale ι}
  (s : Budget.Scale) (T : LiveProgress.Tests E) (H : Family D r q Ω J)

inductive PhysicalTests : Prop where
  | run {V L K W₀ W₁ : Type*} {Z : L → Type*}
      [Fintype Ω] [Fintype L] [∀ l, Fintype (Z l)] [Fintype V] [Fintype K]
      [Fintype W₀] [Fintype W₁]
      {π : Resample.Law Ω} {G : Ω → Prop} {X : V → Ω → Bool} {label : α → V}
      {R : Records Ω L Z} {n : ℕ} {b : ℝ} {e₀ e₁ : E}
      (S : Source H s π G X label R n)
      (P₀ : Transcript (reference H) W₀) (B : Ω → Batch α K)
      (P₁ : Transcript (exchange H B) W₁)
      (F₀ : Experiment S P₀.emission T b e₀) (F₁ : Experiment S P₁.emission T b e₁)
      (hb : 0 < b) (route : Ω → J → List K)
      (hr : ∀ o ∈ H.ν.support, ∀ j ∈ H.μ.support,
        Telescopes r (H.V o).f (B o).sites (route o j) (H.b o j) (H.V o).b)
      (h : ∀ o ∈ H.ν.support, Balanced (B o) (H.V o).f H.μ (route o))
      (hc : ∀ o ∈ H.ν.support, ∀ j, |(B o).scalar j| ≤ H.R * H.B o) :
      PhysicalTests

variable {s T H}

namespace PhysicalTests

theorem edge (A : PhysicalTests s T H) :
    H.EdgeControl (s.p 32000) (s.p (-31680000)) := by
  cases A with
  | run S _ _ _ _ _ _ _ _ _ _ => exact S.edges

theorem cap (A : PhysicalTests s T H) : priceCap H ≤ s.p 32001000 := by
  cases A with
  | run S _ _ _ _ _ _ _ _ _ _ => exact S.cap

theorem signals (A : PhysicalTests s T H) (hq : T.quiet s)
    {ext : Signal H.ν (Option ι)}
    (he : Nonempty (ext.Exterior q.cost (H.normalized H.repPrice) H.outsideW
      (1 / s.p 32000 ^ 3))) :
    Nonempty (H.Signals (s.p 32000)) := by
  cases A with
  | run S P₀ B P₁ F₀ F₁ hb route hr h hc =>
    obtain ⟨a⟩ := F₀.reading S hb hq (P₀.spec (reference_spec H))
    obtain ⟨b⟩ := F₁.reading S hb hq (P₁.spec (telescoping_exchange r H B route hr h hc))
    exact ⟨⟨ext, _, _, he.some, a, b⟩⟩

end PhysicalTests
end
end SFM.InternalPrice
