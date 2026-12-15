module

public import SFM.BaseFieldRegime
public import SFM.BaseFieldNumeric
public import SFM.BaseFieldSelected

/-!
# Organizing calibrated offers by common geometry

Only occupied groups are formed. Distinct cells in a group have
disjoint neighborhoods. All group labels are determined by actual
offers, even in the branch with no occupied groups.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β W : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] [Fintype W]
  (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (U : Frame P.layout r (scale P k) Ω)

structure Bundle (hA : 0 < A) (l : List (Instruction α P.Index))
    (τ : Instruction α P.Index → ℝ) (v : Direction (Fintype.card V) d) (W : Type) where
  index : W → CellIndex v
  row : ∀ w, R.Selected P U ⟨v,index w⟩ hA l τ
  j : ContactIndex n
  a : W → ℝ
  contact : ∀ w, R.Contact P U ⟨v,index w⟩ (row w).Z j (a w)
  mode : ∀ w i, Two s (a w) (contactScale j) ↔ Two s (a i) (contactScale j)
  keep : ∀ w, ¬ Current.Active.omitted (H := H) (width v) (index w)
  parity : Parity (fun w => (index w).val)

structure Dispatch (hA : 0 < A) (l : List (Instruction α P.Index))
    (τ : Instruction α P.Index → ℝ) where
  row : ∀ w, R.kept P U w → R.Selected P U w hA l τ
  j : ∀ w, R.kept P U w → ContactIndex n
  a : ∀ w, R.kept P U w → ℝ
  contact : ∀ w h, R.Contact P U w (row w h).Z (j w h) (a w h)

variable {R P U} {hA : 0 < A} {l : List (Instruction α P.Index)}
  {τ : Instruction α P.Index → ℝ}

theorem prepare (hs : Strong H) (hr : P.OnRows U)
    (h : ∀ w, R.kept P U w → Nonempty (R.Selected P U w hA l τ)) :
    Nonempty (R.Dispatch P U hA l τ) := by
  let row := fun w hk => Classical.choice (h w hk)
  choose j a c using fun w hk => R.contact P U w (row w hk).Z hs hr
  exact ⟨row,j,a,c⟩

namespace Dispatch
open Division
variable (D : R.Dispatch P U hA l τ)

def marks (w : Window V d) : Option (Mark n) :=
  if h : R.kept P U w then some (D.j w h, decide (Two s (D.a w h) (contactScale (D.j w h))))
  else none

theorem skipped (w : Window V d) (hw : classify D.marks w = none) :
    ¬ R.kept P U w := by
  have hh := (Division.skipped D.marks w).mp hw
  intro hk
  simp [marks,hk] at hh

variable (i : Active D.marks)

abbrev atCell (w : Group D.marks i) : Window V d := ⟨i.val.1,cell D.marks i w⟩

theorem tagged (w : Group D.marks i) :
    D.marks (D.atCell i w) = some i.val.2.2 := by
  rw [atCell,pack D.marks i w]
  exact (spec D.marks i w).2.2

theorem keep (w : Group D.marks i) : R.kept P U (D.atCell i w) := by
  have hh := D.tagged i w
  by_contra hk
  simp [marks,hk] at hh

theorem tag_eq (w : Group D.marks i) :
    D.j (D.atCell i w) (D.keep i w) = i.val.2.2.1 ∧
    (Two s (D.a (D.atCell i w) (D.keep i w)) (contactScale i.val.2.2.1) ↔
      i.val.2.2.2 = true) := by
  have hh := D.tagged i w
  rw [marks,dite_eq_left (D.keep i w)] at hh
  have hj := congrArg Prod.fst (Option.some.inj hh)
  have hb := congrArg Prod.snd (Option.some.inj hh)
  refine ⟨hj,?_⟩
  change decide (Two s (D.a (D.atCell i w) (D.keep i w))
    (contactScale (D.j (D.atCell i w) (D.keep i w)))) = i.val.2.2.2 at hb
  change D.j (D.atCell i w) (D.keep i w) = i.val.2.2.1 at hj
  rw [← hb,decide_eq_true_eq,hj]

def bundle : R.Bundle P U hA l τ i.val.1 (Group D.marks i) where
  index := cell D.marks i
  row w := D.row _ (D.keep i w)
  j := i.val.2.2.1
  a w := D.a _ (D.keep i w)
  contact w := (D.tag_eq i w).1 ▸ D.contact _ (D.keep i w)
  mode w u := (D.tag_eq i w).2.trans (D.tag_eq i u).2.symm
  keep w := (D.keep i w).2
  parity := parity D.marks i

end Dispatch
end
end SFM.LiveProgress.Reset.Design
