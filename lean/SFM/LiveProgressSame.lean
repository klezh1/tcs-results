module

public import SFM.LiveProgressSeries

/-!
# Shared depth parameters across all resets

Every slot's depth is selected from a condition depending only on
its radius, the mesh and the original cardinality. Changes to the
underlying distance table do not enter the selection.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset
open Finset Sparse CenterUpdate
open scoped Classical
noncomputable section

variable {V Ω σ κ : Type*} [Fintype V] [Fintype Ω] [Fintype κ] [DecidableEq V]
  [Fintype σ] {s : Budget.Scale} (H : CenterUpdate.Current s V Ω σ κ)
  {n : ℕ} {a ζ : ℝ}

def fixed_sheets (hz : Tick s ζ) (hn : s.n = n)
    (ha : s.p (-2) ≤ a) (ha' : a ≤ 1)
    (hpoly : 1024 * (levels (Fintype.card V) : ℝ) ≤ s.p 1) :
    Sheets H n a ζ :=
  let pick := fun k => Grid.choose hz (H.G.factor k) hn (H.supports.hi k) ha ha' hpoly
  let g := fun k => (pick k).choose_spec.2
  let prep := fun k => prepare H k (g k)
  ⟨fun k => (pick k).choose,fun k => (pick k).choose_spec.1,g,fun k => (prep k).choose,
    fun k => (prep k).choose_spec.1,fun k => (prep k).choose_spec.2⟩

end
end SFM.LiveProgress.Reset
