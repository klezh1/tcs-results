module

public import SFM.FilterMeshSigns
public import SFM.FilterMeshMasks
public import SFM.LiveProgressPrimary

/-!
# A common activated threshold on a retained fiber

Any accepted threshold at one retained row works on the whole fiber.
The existence argument may select the largest rectangle on that row.
The common-sign argument also allows a different selection rule.
-/

@[expose] public section
namespace SFM.FilterMesh
open Finset Widths Folds BaseField BaseField.Windows
open scoped Classical
noncomputable section

variable {d N : ℕ} {v : Direction N d} {j : ℤ} {ι Ω : Type}
    [Fintype ι] [DecidableEq ι] {q φ : ι → ℝ} {V : Finset Ω} {f : Ω → Finset ι → ℝ}

theorem depth_le (d : ℕ) : 2^(d+3) ≤ ticks d := by
  rw [ticks,Repair.Dyadic.size,pow_add,mul_comm (2^d)]
  exact Nat.mul_le_mul_right _ (by decide)

structure Offer (q φ : ι → ℝ) (v : Direction N d) (j : ℤ)
    (V : Finset Ω) (f : Ω → Finset ι → ℝ) where
  y : ℝ
  on_grid : y ∈ points d
  lower : lo (width v) j < y
  upper : y ≤ hi (width v) j
  depth : ℕ
  cap : depth ≤ d+3
  positive : ∀ o ∈ V, 0 < fee q φ v j (f o)
  accept : ∀ o ∈ V, fee q φ v j (f o) ≤ cost q φ v y (f o)
  exact : ∀ o ∈ V, depth = roundIndex (d+3) (fee q φ v j (f o)) (cost q φ v y (f o))
  cell : Cell v j

namespace Offer
variable (A : Offer q φ v j V f)

theorem chosen (o : Ω) (ho : o ∈ V) :
    Chosen (points d) q φ j (width v) (1 / 2 ^ A.depth) (profile (f o) q φ A.y) (f o) := by
  refine ⟨A.y,A.on_grid,A.lower,A.upper,rfl,A.accept o ho,d+3,A.cell.covered A.on_grid A.lower,?_⟩
  rw [A.exact o ho]
  rfl

theorem real_price (o : Ω) (ho : o ∈ V) : 0 < profile (f o) q φ A.y :=
  pos_of_mul_pos_right ((A.positive o ho).trans_le (A.accept o ho))
    (mul_nonneg zero_le_two (width_pos v).le)

theorem depth_bound : 2 ^ A.depth ≤ ticks d :=
  (Nat.pow_le_pow_right (by decide) A.cap).trans (depth_le d)

theorem gap : levelGap (points d) A.y = step d :=
  gap_eq A.on_grid ((limits A.cell.left).1.trans_lt A.lower)

end Offer

namespace Cell
variable (C : Cell v j) {o₀ : Ω}
    (hp : 0 < fee q φ v j (f o₀))
    (hs : ∀ o ∈ V, Same q φ v j (f o₀) (f o))

def use_threshold (y : ℝ) (hy : y ∈ points d) (hl : lo (width v) j < y)
    (hu : y ≤ hi (width v) j) (ht : fee q φ v j (f o₀) ≤ cost q φ v y (f o₀)) :
    Offer q φ v j V f where
  y := y
  on_grid := hy
  lower := hl
  upper := hu
  depth := roundIndex (d+3) (fee q φ v j (f o₀)) (cost q φ v y (f o₀))
  cap := roundIndex_le ..
  positive o ho := (hs o ho).positive.mp hp
  accept o ho := ((hs o ho).accept y).mp ht
  exact o ho := (hs o ho).depth y
  cell := C

include C hp hs in
theorem offer : Nonempty (Offer q φ v j V f) := by
  obtain ⟨y,hy,hl,hu,ht⟩ := C.accepts (profile (f o₀) q φ) hp
  exact ⟨C.use_threshold hp hs y hy hl hu ht⟩

end Cell
end
end SFM.FilterMesh
