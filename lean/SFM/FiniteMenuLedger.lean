module

public import SFM.FiniteMenuLivePacket
public import SFM.BaseFieldSelected
public import SFM.SparseCellChoice
public import SFM.RelativeGainLookup
public import SFM.CenterUpdateExtend

/-!
# Comparison receipts on a live projection

Each window owns a finite list of funded comparison anchors. Two
windows may use the same anchor. The chosen phase can therefore change
when lists are combined. Only the calibration guarantee is fixed in
advance. Replaying a cell must work at every phase satisfying it.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh InformationCost
open Sparse.Parity FiniteMenu FiniteMenu.Catalogue InternalPrice RestrictionAudit
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (M : Global n) (f : Ω → Addr n → ℝ) (ρ : RestrictionAudit.Labels (Fin n) α)
  (paid : List (Addr n)) (rows : Finset Ω)
  (Y : R.Plans P) (S : Sparse.Subdivision s b)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1) (hs : Fintype.card α ≤ n)

structure Inspection where
  μ : SlabSlack.Law Ω
  m : List (Addr n)
  keep : μ.support ⊆ rows
  longer : paid ⊆ m
  site : Site μ f M.target m ρ P.layout
  order : α ↪ ℕ
  U : site.Measurements order (scale P k)

abbrev Funded (a : List (Instruction α P.Index)) :=
  Install.Funded P.layout.A (expand ρ) a paid rows (fun o => table ρ (f o))

namespace Inspection
variable {P M f ρ paid rows} (X : Inspection (k := k) P M f ρ paid rows)

def Accurate {a : List (Instruction α P.Index)}
    (W : Install.Lookup P.layout.A (expand ρ) a X.m) :=
  ∀ o ∈ X.μ.support, ∀ I : Instruction α P.Index, I.anchor ∈ a →
    I.cost P.layout.A (table ρ (f o)) (W.phase I) ≤ I.target P.layout.A (table ρ (f o))

omit [DecidableEq V] in
theorem table_eq (o : Ω) (ho : o ∈ X.μ.support) : (X.U.frame.V o).f = table ρ (f o) := by
  rw [X.U.table o ho]
  funext a
  exact local_some _ _ _ a

omit [DecidableEq V] in
theorem actual {a : List (Instruction α P.Index)}
    {W : Install.Lookup P.layout.A (expand ρ) a X.m} (h : X.Accurate W) :
    ∀ o ∈ X.μ.support, ∀ I : Instruction α P.Index, I.anchor ∈ a →
      I.cost P.layout.A (X.U.frame.V o).f (W.phase I) ≤
        I.target P.layout.A (X.U.frame.V o).f := by
  intro o ho
  rw [X.table_eq o ho]
  exact h o ho

end Inspection

def Source :=
  ∀ (μ : SlabSlack.Law Ω) (m : List (Addr n)), μ.support ⊆ rows → paid ⊆ m →
    Reply μ f M.target m →
    ∃ D : Site μ f M.target m ρ P.layout, ∃ r : α ↪ ℕ,
      Nonempty (D.Measurements r (scale P k))

def PrimaryPermit (w : Window V d) :=
  ∃ a : List (Instruction α P.Index), Funded P f ρ paid rows a ∧
    ∀ (X : Inspection (k := k) P M f ρ paid rows) (pool : List (Instruction α P.Index)),
      a ⊆ pool → ∀ W : Install.Lookup P.layout.A (expand ρ) pool X.m, X.Accurate W →
      R.kept P X.U.frame w →
      Nonempty (R.Selected P X.U.frame w (subdivision_pos s n) pool W.phase)

def StripPermit (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2)) :=
  ∃ a : List (Instruction α P.Index), Funded P f ρ paid rows a ∧
    ∀ (X : Inspection (k := k) P M f ρ paid rows) (pool : List (Instruction α P.Index)),
      a ⊆ pool → ∀ W : Install.Lookup P.layout.A (expand ρ) pool X.m, X.Accurate W →
      R.CellChoice P X.U.frame Y S hc hs W.phase j i w pool

structure Ledger : Prop where
  source : Source (k := k) P M f ρ paid rows
  primary : ∀ w, R.PrimaryPermit P M f ρ paid rows w
  sparse : ∀ j i w, R.StripPermit P M f ρ paid rows Y S hc hs j i w

end
end SFM.LiveProgress.Reset.Design
