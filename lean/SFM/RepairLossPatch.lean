module

public import SFM.RepairLossCoarse
public import SFM.EpochCountsBank
public import SFM.FrozenBankCoarse

/-!
# Fixed query addresses of a repaired sparse trial

Fine rows use the common stored prefixes at all undisturbed ties.
Coarse rows split at the marks, with no dependence on the deposit.
Each trial also needs at most four quotient corners.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate Sparse.Parity BaseField InformationCost InternalPrice
open FiniteMenu FiniteMenu.Parameters FiniteMenu.Catalogue
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d b : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  (Y : R.Plans P) (S : Sparse.Subdivision s b)
  (hc : 2 * Boost.distortion (Fintype.card V) ≤ s.p 1)
  (hs : Fintype.card α ≤ n)
  (x : R.Samples P Y) (old : R.Phases) (proj : Finset α → Addr n)
  (j : Entries V κ n) (i : R.Groups j) (w : Rows (n^2)) (a z : Fin (repeats n))

local notation "K₀" => R.rowCanon P Y S hc hs x old j i w a z
local notation "J₀" => R.trialJob P Y S hc hs x old j i w a z
local notation "χ₀" => R.rowMarks P Y S hc hs x old j i w a z
local notation "F₀" => R.rowLabels P j i w
local notation "T₀" => Region (R.height j i) (Prod.snd i) w P.layout.q

abbrev rowCorners :=
  (J₀).S.corners (priorAtoms P.layout.A (R.height j i) i.2 w P.layout.q) (F₀) proj

def fixedPatch (χ : Finset (Fin (F₀).length)) : Finset (Addr n) :=
  if hv : Nonempty T₀ then
    let L := R.rowPort P hs j i w (Classical.choice hv)
    (if hr : R.height j i ≤ s.n ^ ((-1:ℝ)/3) then
       (K₀).withdraw L proj (R.commonRow P Y S hc hs x old j i w a z hr)
     else (K₀).coarseReads L proj χ) ∪ R.rowCorners P Y S hc hs x old proj j i w a z
  else ∅

def patchInvoice : R.ReadList := fun j i w a z =>
  R.fixedPatch P Y S hc hs x old proj j i w a z (R.rowMarks P Y S hc hs x old j i w a z)

theorem patchInvoice_fine (hr : R.height j i ≤ s.n ^ ((-1:ℝ)/3)) (v : T₀) :
    R.patchInvoice P Y S hc hs x old proj j i w a z =
      (K₀).withdraw (R.rowPort P hs j i w v) proj
        (R.commonRow P Y S hc hs x old j i w a z hr) ∪
      R.rowCorners P Y S hc hs x old proj j i w a z := by
  rw [patchInvoice,fixedPatch,dite_eq_left (show Nonempty T₀ from ⟨v⟩)]
  dsimp only
  rw [dite_eq_left hr]
  rfl

theorem patchInvoice_coarse (hr : ¬ R.height j i ≤ s.n ^ ((-1:ℝ)/3)) (v : T₀) :
    R.patchInvoice P Y S hc hs x old proj j i w a z =
      (K₀).coarseReads (R.rowPort P hs j i w v) proj χ₀ ∪
      R.rowCorners P Y S hc hs x old proj j i w a z := by
  rw [patchInvoice,fixedPatch,dite_eq_left (show Nonempty T₀ from ⟨v⟩)]
  dsimp only
  rw [dite_eq_right hr]
  rfl

theorem patchInvoice_card :
    (R.patchInvoice P Y S hc hs x old proj j i w a z).card ≤
      (2*(χ₀).card+2)*((K₀).scene.keys.length+1) + 4 := by
  by_cases hv : Nonempty T₀
  · let v := Classical.choice hv
    have hc' : (R.rowCorners P Y S hc hs x old proj j i w a z).card ≤ 4 :=
      Repair.four_card _ _ _
    by_cases hr : R.height j i ≤ s.n ^ ((-1:ℝ)/3)
    · rw [R.patchInvoice_fine P Y S hc hs x old proj j i w a z hr v]
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ hc')
      have hh := (K₀).withdraw_card (R.rowPort P hs j i w v) proj χ₀
        (K' := R.commonRow P Y S hc hs x old j i w a z hr) rfl
        (R.clean_row P Y S hc hs x old j i w a z hr)
      exact hh.trans (Nat.mul_le_mul_right _ ((show ∀ m : ℕ, m + 1 ≤ 2 * m + 2 by omega) _))
    · rw [R.patchInvoice_coarse P Y S hc hs x old proj j i w a z hr v]
      exact (card_union_le _ _).trans (Nat.add_le_add
        ((K₀).coarseReads_card (R.rowPort P hs j i w v) proj χ₀) hc')
  rw [patchInvoice,fixedPatch,dite_eq_right hv,card_empty]
  exact Nat.zero_le _

end
end SFM.LiveProgress.Reset.Design
