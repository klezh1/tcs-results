module

public import SFM.InternalPricePrimaryPositions

/-!
# Charging the occupied positions of selected windows

A single position may pay for one enlarged cell of each parity in
each direction, irrespective of the number of atoms tied there.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design.Pilots
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows FilterMesh FilterPilot
open Widths FiniteMenu FiniteMenu.Catalogue InformationCost InternalPrice
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] {R : Design H k n d} {P : H.Active α}
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  {U : D.Measurements r (scale P k)}
  (changed : R.CellSet P U → Prop) (Y : Finset ℝ)

theorem weight_cover (h : ∀ a, changed a → occupied a ⊆ Y) :
    weight changed ≤ s.p 1 * (Y.card : ℝ) := by
  let J := Σ a : ↥(univ.filter changed), ↥(occupied a.val)
  let Z := ↥Y
  let F : J → Direction (Fintype.card V) d × Z × Bool :=
    fun a => tag a.1.val.val (⟨a.2.val,h _ (mem_filter.mp a.1.property).2 a.2.property⟩ : Z)
  have hin : Function.Injective F := by
    rintro ⟨⟨⟨⟨v,j⟩,p⟩,q⟩,⟨y,hy⟩⟩ ⟨⟨⟨⟨v',j'⟩,p'⟩,q'⟩,⟨y',hy'⟩⟩ he
    have hv : v = v' := congrArg Prod.fst he
    have hu : y = y' := congrArg (fun z => z.2.1.val) he
    have hp : parity j = parity j' := congrArg (fun z => z.2.2) he
    cases hv
    cases hu
    have hj : j = j' := Subtype.ext (unique_index (width_pos v) (parity_eq hp)
      (at_position _ hy).2 (at_position _ hy').2)
    cases hj
    rfl
  have hb := Fintype.card_le_of_injective F hin
  unfold J Z at hb
  rw [Fintype.card_sigma,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool] at hb
  simp only [Fintype.card_coe] at hb
  have hm (m t : ℕ) : m * (t * 2) = 2 * m * t := by ring
  rw [hm] at hb
  have ht := Nat.cast_le (α := ℝ) |>.mpr hb
  push_cast at ht
  rw [weight,← sum_attach]
  exact ht.trans (mul_le_mul_of_nonneg_right R.room.directions (Nat.cast_nonneg _))

end
end SFM.LiveProgress.Reset.Design.Pilots

