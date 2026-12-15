module
public import SFM.FilterPrimaryBatch
public import SFM.SlabLocalPrimarySize

/-!
# A polynomial number of primary trial words

There are at most n directions and n³ cells per direction, including
cells with zero fee. Dropping inactive or omitted cells preserves the
same bound.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows FilterMesh FilterPilot
open Widths FiniteMenu FiniteMenu.Catalogue InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β W : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  (U : D.Measurements r (scale P k)) (w : W → Window V d)

include R in
theorem window_count : Fintype.card (Window V d) ≤ n^4 := by
  have hn := Sparse.SceneScale.large R.size
  have hp : 0 < n^2 := pow_pos (by omega) _
  have hc : (points d).card ≤ n^3 := by
    have ht := ticks_le R.size R.tick
    refine card_image_le.trans ?_
    rw [card_range,pow_succ]
    exact le_trans (by omega : ticks d + 1 ≤ n^2 * 2) (Nat.mul_le_mul_left _ (by omega))
  unfold Window Index
  rw [Fintype.card_sigma]
  refine (sum_le_sum fun a _ => le_trans ?_ hc).trans ?_
  · rw [Fintype.card_coe]
    exact card_image_le
  · rw [sum_const,nsmul_eq_mul,card_univ,pow_succ' n 3]
    exact Nat.mul_le_mul_right _ R.mesh_directions

abbrev CellSet := {a : Window V d // R.kept P U.frame a}

theorem pilot_count : Fintype.card (R.CellSet P U) ≤ n^48 :=
  (Fintype.card_subtype_le _).trans (R.window_count.trans
    (Nat.pow_le_pow_right (by have := Sparse.SceneScale.large R.size; omega) (by decide)))

abbrev PrimaryPilots := R.Pilots P U (fun a : R.CellSet P U => a.val)

theorem primary_pilots (h : Large s n) (hM : M.Ready) (paid : R.primary_paid P ρ l) :
    Nonempty (R.PrimaryPilots P U) :=
  R.pilots P U _ h hM paid (fun a => a.property.1)

end
end SFM.LiveProgress.Reset.Design
