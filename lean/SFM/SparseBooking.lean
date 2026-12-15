module
public import SFM.SparseProgramDeck
public import SFM.BaseFieldBooking

/-!
# Physical sparse bookings

All the families use the same depth and the same minimum separation.
The phase is indexed by the installed comparison anchor, before the
interleaving is chosen.
-/

@[expose] public section
namespace SFM.Sparse.Parity.Plan
open Finset BaseField BaseField.Slots Board Slab LiveProgress PressureAssembly
open scoped Classical
noncomputable section

variable {α ι σ β Ω Y Z : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype Z]
  [Nonempty Z] [Fintype α] [DecidableEq α] [Fintype σ] [LinearOrder β]
  {D : Layout α ι σ} {ord : α ↪ β} {scale : Slab.Scale ι}
  {K M b : ℕ} {R : ℕ → ℝ} {h : ℕ → ℕ} {U : Finset ι} {φ : ℕ → ι → ℝ} {ζ ε : ℝ}
  {P : Plan D.q φ K M h R ζ U ε b} (A : Frame D ord scale Ω)
  (Q : P.Decision A.ν.support (oracle A)) (i : Families K)
  {s : Budget.Scale} {n m N : ℕ} {D' : ι → ι → ℝ} {a δ u C : ℝ}
  {y : Y → ι → ℝ} {z : Z → ι → ℝ}
  (B : Prepared s n m N a δ u (R i.1) C D' D.q y z)
  (H : Reference n D.A D.q D.order) (j k : Rows M → Fin m)
  (t : Instruction α ι → ℝ) (ht : ∀ w, (rowJob A Q i B H j k w).T.supports t)

def booking : BaseField.Booking (fun w => (rowJob A Q i B H j k w).T)
    (windows A Q i) (fun w => priorAtoms D.A (R i.1) i.2 w D.q) s where
  atom w := (rowJob A Q i B H j k w).atoms
  score w := (rowJob A Q i B H j k w).center
  predecessor w := by
    have he := clock_start A Q i B H j k w
    dsimp only [Scene.Bands.start] at he
    rw [(rowJob A Q i B H j k w).atoms] at he
    exact he
  probability w := (Q.range i w).2
  phase := t
  support := ht
  executable w := (rowJob A Q i B H j k w).built.executable
  K := PriceTransport.passes n (SceneScale.depth n)
  passes w := by
    rw [Scene.K,(rowJob A Q i B H j k w).size,(rowJob A Q i B H j k w).depth]
  d := SceneScale.floor s
  floor := s.mono (show (-32000321:ℤ) ≤ -32000320 by decide)
  distance w := (rowJob A Q i B H j k w).floor.ge

theorem booking_cost (hh : ∀ x y, scale.cost (some x) (some y) ≤ D' x y) (w : Rows M)
    (x : ι) (hx : x ∈ Parity.selected (R i.1) i.2 w D.q D.order)
    (y : ι) (hy : y ∈ Parity.selected (R i.1) i.2 w D.q D.order) :
    scale.cost (some x) (some y) ≤ (rowJob A Q i B H j k w).S.cost x y :=
  (hh x y).trans_eq ((rowJob A Q i B H j k w).metric x hx y hy).symm

end
end SFM.Sparse.Parity.Plan

