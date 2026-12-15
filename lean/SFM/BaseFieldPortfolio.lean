module

public import SFM.BaseFieldCatalog
public import SFM.LiveProgressFields

/-!
# A family tested in a common catalog

The maps from the primary choices into a catalog need not be surjective.
Additional settings (for instance, from the sparse families) preserve
every required placement. The maximum slack is always computed on the
same final catalog.
-/

@[expose] public section
namespace SFM.BaseField
open Slab LiveProgress
noncomputable section

variable {α ι σ β Ω E : Type} [Fintype α] [Fintype ι] [Fintype σ]
    [DecidableEq α] [DecidableEq ι] [LinearOrder β]
    {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}

structure Portfolio (V : Frame D r t Ω) (s : Budget.Scale) (Y : Tests E)
    (h : V.Positive) (L : ℝ) (J : Ω → ℝ) where
  Index : Type
  [fin : Fintype Index]
  pairs : Index → V.Pair
  presented : ∀ i, Presented (pairs i) s Y h L
  use_catalog : ∀ {I : Type} [Fintype I] {f : I → V.Card} (F : ∀ i, (f i).Entry),
    (∀ i, (pairs i).B.Listed (pairs i).L (pairs i).R f) →
    V.Primary s Y h (Frame.Card.settings F) J

attribute [instance] Portfolio.fin

end
end SFM.BaseField
