module

public import SFM.InternalPricePrimaryInstall
public import SFM.InternalPriceInvoiceCost
public import SFM.EpochCountsReadGrid
public import SFM.BaseFieldPrimaryChart

/-!
# A public comparison design on each attempted primary trial

A trial word fixes the threshold and angular ordering. The comparison
itself uses only the public geometry. The threshold fee, initial
position prices, sorting keys and pilot bills fit the common menu.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot
open Widths InternalPrice InformationCost FiniteMenu FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (v : Direction (Fintype.card V) d) {j : ℤ}
  (x : Region (width v) j P.layout.q) (hA : 0 < A) (t : ℝ × Fin (phases d))
  (hs : Fintype.card α ≤ n)

def primary_design : (R.primaryScene P v x hA t).Design (block P.layout (width v) j) :=
  R.primaryDesign P v x hA t hs

theorem primary_built :
    (R.primary_design P v x hA t hs).Built (R.primaryScene P v x hA t).mainWitness
      (prior P.layout (width v) j) :=
  R.chart_built P v x hA t hs

variable {G : Global n}

include R in
omit [Fintype α] [DecidableEq α] in
theorem primary_period (hg : G.Sized) : Listed G.numbers (2*width v) := by
  have hn := Sparse.SceneScale.large R.size
  have hb : ticks d ≤ G.bound :=
    (ticks_le R.size R.tick).trans (hg.finite_power (by decide) (by omega))
  have hd : Repair.Dyadic.size d ≤ G.bound :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans hb
  refine ⟨_,G.fraction ((count_le v).trans hb) hd,?_⟩
  rw [count,width,BaseField.Windows.height,BaseField.span,Repair.Dyadic.unit]
  push_cast
  ring

theorem primary_small :
    Runs.Small d (2^d)
      (fun i => (R.primaryScene P v x hA t).q ((R.primaryScene P v x hA t).label i) - 0)
      (block P.layout (width v) j) := by
  apply Runs.dyadic_small
  intro i hi
  rw [R.primary_center P v x hA t i hi]
  exact ⟨⟨P.layout.lo i,P.layout.hi i⟩,Reset.aligned P R.mesh i⟩

end
end SFM.LiveProgress.Reset.Design
