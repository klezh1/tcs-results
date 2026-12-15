module

public import SFM.BaseFieldChartMirror

/-!
# Local scene with a dominating comparison metric

All nonphysical parameters are read through the ordinal enumeration.
The source metric can be enlarged as long as the same field bank
separates it and the radius bounds remain valid.
-/

@[expose] public section
namespace SFM.Repair.Port
open Finset BaseField Interleave PriceTransport PriceTransport.Pass BaseField.Slots
open scoped Classical
noncomputable section

variable {B α ι γ Z : Type} [Fintype B] [DecidableEq B] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype Z]

structure Envelope (S : Scene α ι γ Z) (e : B ≃ γ) where
  D : B → B → ℝ
  metric : Layers.IsPseudometric D
  dominates : ∀ i j, S.D (e i) (e j) ≤ D i j
  separate : ∀ i j, ∃ w, D i j ≤ S.C * |S.z w (e i) - S.z w (e j)|
  cap : ∀ i j, D i j ≤ 2
  room : 2 + 2 * (S.C*S.u) ≤ 2^S.depth * (S.d/2)

namespace Envelope
variable {S : Scene α ι γ Z} {e : B ≃ γ} (A : Envelope S e)

omit [Fintype B] [DecidableEq B] in
theorem reach (i j : B) : A.D i j ≤ 2^S.depth * (S.d/2) := by
  exact (A.cap i j).trans ((le_add_of_nonneg_right (mul_nonneg zero_le_two
    S.effective.le)).trans A.room)

def scene : Scene B B B Z where
  atom := atOne
  disjoint _ _ h := disjoint_singleton.mpr h
  label := id
  q := S.q ∘ e
  z w := S.z w ∘ e
  D := A.D
  metric := A.metric
  C := S.C
  one := S.one
  separates := A.separate
  lip i j := (S.lip (e i) (e j)).trans
    (mul_le_mul_of_nonneg_left (A.dominates i j) (by norm_num))
  F := univ.filter fun i => e i ∈ S.F
  G := univ.filter fun i => e i ∈ S.G
  N := S.N
  a := S.a
  b := S.b
  u := S.u
  h := S.h
  tracks := S.tracks.pullback e
  pitch := S.pitch
  span i j := S.span (e i) (e j)
  n := S.n
  size := S.size
  depth := S.depth
  levels := S.levels
  depth_le := S.depth_le
  d := S.d
  floor := S.floor
  lower := S.lower
  upper := S.upper
  aspect i j := (add_le_add_left (A.cap i j) _).trans
    (A.room.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
  tie_aspect := A.reach

theorem left (i : B) : i ∈ A.scene.F ↔ e i ∈ S.F := by simp [scene]

theorem right (i : B) : i ∈ A.scene.G ↔ e i ∈ S.G := by simp [scene]

def mirror (L : Port B α ι) (ha : S.atom = L.atom)
    (hf : ∀ i, Disjoint L.pre (L.atom (L.e i))) (hl : ∀ i, e i = S.label (L.e i)) :
    L.Mirror A.scene S where
  e := e
  atom := rfl
  target := ha
  free := hf
  label := hl
  distance i j := by
    rw [Scene.cost,← hl,← hl]
    exact A.dominates i j
  q _ := rfl
  z _ _ := rfl
  left := A.left
  right := A.right
  C := rfl
  N := rfl
  b := rfl
  u := rfl
  h := rfl
  n := rfl
  d := rfl
  depth := rfl

end Envelope
end
end SFM.Repair.Port
