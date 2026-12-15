module
public import SFM.FilterPrimaryPool
public import SFM.FiniteMenuLedger

/-!
# Replaying a primary pilot against any later calibrated ledger

The local receipt stores all trial anchors of this cell. New phases
may be chosen on a smaller fiber. Its final observations and the
surviving row guarantee then suffice to run the public selector again.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design.Pilots
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows FilterMesh FilterPilot
open Widths FiniteMenu FiniteMenu.Catalogue InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β W : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] {R : Design H k n d} {P : H.Active α}
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  {U : D.Measurements r (scale P k)}
  (B : R.PrimaryPilots P U) (hA : 0 < A) (i : R.CellSet P U → Fin M.letters)
  (hs : Fintype.card α ≤ n) (changed : R.CellSet P U → Prop)
open InternalPrice RestrictionAudit

def localActs (a : R.CellSet P U) := Install.pool (B.acts hA i hs a)

theorem local_part {a : R.CellSet P U} (ha : changed a) :
    B.localActs hA i hs a ⊆ B.pool hA i hs changed := by
  intro I hI
  obtain ⟨j,hj⟩ := (Install.member _).mp hI
  exact (B.part hA i hs changed ha j).subset hj

def Receipt (a : R.CellSet P U) (paid : List (Addr n)) :=
  ∀ j, (B.trial a).accepted (i a) j = true → ∀ m : List (Addr n), paid ⊆ m →
    ∀ τ : Instruction α P.Index → ℝ,
      (∀ I ∈ B.acts hA i hs a j, I.physical P.layout.A (expand ρ) (τ I) ⊆ m) →
        Nonempty ((B.design hA i hs a j).Measured
          (prior P.layout (width a.val.1) a.val.2) (expand ρ) M m τ)

variable {paid : List (Addr n)} {rows : Finset Ω} (a : R.CellSet P U)

theorem permit (h : Large s n) (hv : Fintype.card V ≤ n+2)
    (ha : Listed M.numbers ((subdivision s n:ℝ)^2))
    (hr : rows ⊆ ν.support) (hl : l ⊆ paid)
    (hf : ∀ o ∈ rows, ¬ (B.batch (subdivision_pos s n)).bad i o)
    (fund : Funded P f ρ paid rows (B.localActs (subdivision_pos s n) i hs a))
    (read : B.Receipt (subdivision_pos s n) i hs a paid) :
    R.PrimaryPermit P M f ρ paid rows a.val := by
  refine ⟨_,fund,?_⟩
  intro X p hp W hw _
  have hsub (j : Fin (Parameters.repeats n)) : B.acts (subdivision_pos s n) i hs a j ⊆ p :=
    fun _ hI => hp ((Install.sublist (B.acts (subdivision_pos s n) i hs a) j).subset hI)
  refine (B.trial a).replay (B.x a) (subdivision_pos s n) (i a)
    (B.design (subdivision_pos s n) i hs a) W X.U (X.keep.trans hr)
    h hv hs ha (fun j _ => R.primary_built P a.val.1 (B.x a) (subdivision_pos s n)
      ((B.trial a).word (i a) j) hs) (fun j _ => hsub j) ?_ (fun _ hx => X.longer (hl hx))
    (fun o ho => B.safe (hf o (X.keep ho)) a) (X.actual hw)
  intro j hj
  apply read j hj _ X.longer
  intro I hI
  apply W.paid
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
  rw [Instruction.anchor_anchor]
  exact hsub j (List.mem_map_of_mem hJ)

end
end SFM.LiveProgress.Reset.Design.Pilots
