module

public import SFM.Widths

/-!
# A finite dyadic bill for exact differences of order prices

Each entry reads two actual prefixes and multiplies their difference
by a bounded signed dyadic. Unused entries may carry weight zero.
-/

@[expose] public section
namespace SFM.BaseField
open Finset
noncomputable section

structure Invoice (α : Type) (m d N : ℕ) where
  a : Fin m → Finset α
  b : Fin m → Finset α
  weight : Fin m → ℤ
  bounded : ∀ i, |weight i| ≤ (N : ℤ)

namespace Invoice
variable {α β : Type} {m d N : ℕ} (I : Invoice α m d N)

def value (f : Finset α → ℝ) :=
  ∑ i, ((I.weight i:ℝ) / (2:ℝ)^d) * (f (I.a i) - f (I.b i))

def map (proj : Finset α → Finset β) : Invoice β m d N where
  a := proj ∘ I.a
  b := proj ∘ I.b
  weight := I.weight
  bounded := I.bounded

theorem map_value (proj : Finset α → Finset β) (f : Finset β → ℝ) :
    (I.map proj).value f = I.value (f ∘ proj) := rfl

end Invoice
end
end SFM.BaseField
