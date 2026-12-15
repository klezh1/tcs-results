module
public import SFM.FilterPrimaryReplay
public import SFM.InternalPricePrimaryTrial

/-!
# Pooled instructions for refreshed primary cells only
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

def design (a : R.CellSet P U) (j : Fin (Parameters.repeats n)) :=
  R.primary_design P a.val.1 (B.x a) hA ((B.trial a).word (i a) j) hs

def acts (a : R.CellSet P U) (j : Fin (Parameters.repeats n)) :=
  (B.design hA i hs a j).acts

def pool :=
  (univ.filter changed).toList.flatMap (fun a => univ.toList.flatMap fun j => B.acts hA i hs a j)

private theorem include_part {X : Type*} {Y : Type*} {v : List X} (g : X → List Y) {x : X} (hx : x ∈ v) :
    (g x).Sublist (v.flatMap g) := by
  induction v with
  | nil => simp at hx
  | cons b v ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.sublist_append_left _ _
    · exact (ih hx).trans (List.sublist_append_right _ _)

theorem part {a : R.CellSet P U} (ha : changed a) (j : Fin (Parameters.repeats n)) :
    (B.acts hA i hs a j).Sublist (B.pool hA i hs changed) :=
  (include_part (B.acts hA i hs a) (x := j) (v := univ.toList) (by simp)).trans
    (include_part (fun b => univ.toList.flatMap (B.acts hA i hs b)) (x := a)
      (v := (univ.filter changed).toList) (by simp [ha]))

theorem anchor {I : Instruction α P.Index} (hI : I ∈ B.pool hA i hs changed) :
    I.anchor = I := by
  obtain ⟨a,_,hv⟩ := List.mem_flatMap.mp hI
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hv
  obtain ⟨J,_,rfl⟩ := List.mem_map.mp hj
  exact Instruction.anchor_anchor _

end
end SFM.LiveProgress.Reset.Design.Pilots
