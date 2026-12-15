module

public import SFM.InternalPricePrimaryRead
public import SFM.FilterPrimaryPool

/-!
# Counting positions over all occupied primary cells

For a fixed direction and parity a rounded price appears in at most
one enlarged cell. The same weight can be restricted to the cells
requiring a fresh installation.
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
  (B : R.PrimaryPilots P U) (hA : 0 < A) (i : R.CellSet P U → Fin M.letters)
  (hs : Fintype.card α ≤ n) (changed : R.CellSet P U → Prop)

def occupied (a : R.CellSet P U) :=
  Runs.occupied P.layout.q (block P.layout (width a.val.1) a.val.2)

theorem at_position (a : R.CellSet P U) {y : ℝ} (hy : y ∈ occupied a) :
    y ∈ univ.image P.layout.q ∧ inside (width a.val.1) a.val.2 y := by
  obtain ⟨u,hu,rfl⟩ := (Runs.mem_occupied P.layout.q).mp hy
  exact ⟨mem_image_of_mem _ (mem_univ _),(mem_block P.layout u).mp hu⟩

theorem all_positions :
    (∑ a : R.CellSet P U, (occupied a).card) ≤
      2 * Fintype.card (Direction (Fintype.card V) d) * (univ.image P.layout.q).card := by
  let J := Σ a : R.CellSet P U, ↥(occupied a)
  let Z := ↥(univ.image P.layout.q)
  let F : J → Direction (Fintype.card V) d × Z × Bool :=
    fun a => tag a.1.val (⟨a.2.val,(at_position a.1 a.2.property).1⟩ : Z)
  have hin : Function.Injective F := by
    rintro ⟨⟨⟨v,j⟩,h⟩,⟨y,hy⟩⟩ ⟨⟨⟨v',j'⟩,h'⟩,⟨y',hy'⟩⟩ he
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
  exact hb.trans_eq (hm _ _)

def weight := ∑ a ∈ univ.filter changed, ((occupied a).card:ℝ)

theorem weight_bound (hk : ((univ.image H.q).card : ℝ) ≤ 863*s.p 31999680) :
    weight changed ≤ s.p 31999683 := by
  have he : weight changed ≤ ∑ a : R.CellSet P U, ((occupied a).card:ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  rw [← Nat.cast_sum] at he
  refine he.trans ((Nat.cast_le.mpr (all_positions (U:=U))).trans ?_)
  push_cast
  have hq : ((univ.image P.layout.q).card:ℝ) ≤ s.p 31999682 := by
    linarith only [P.profile_count hk,s.step_le (show (31999680:ℤ) < 31999681 by decide),
      s.step_le (show (31999681:ℤ) < 31999682 by decide),s.nn 31999680]
  refine (mul_le_mul R.room.directions hq (Nat.cast_nonneg _) (s.nn _)).trans ?_
  rw [s.mul]
  exact s.mono (by decide)

end
end SFM.LiveProgress.Reset.Design.Pilots
