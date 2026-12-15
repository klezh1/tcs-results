module

public import SFM.InternalPriceCanonPatch
public import SFM.InternalPricePolylog
public import SFM.RepairPort

/-!
# Price of a marked comparison tree

The terminal comparisons are always read. One additional position
pays for them even when all sorting intervals are unchanged. The
same estimate applies after expanding through the physical port.
-/

@[expose] public section
namespace SFM.Sparse.Canon
open Finset BaseField BaseField.Slots BaseField.Scene Repair Interleave InternalPrice
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {Y Z : Type} [Fintype Y] [Fintype Z]
    {n N l : ℕ} {a b u h C : ℝ} (K : Canon s Y Z n N l a b u h C)
    {K' : Canon s Y Z n N l a b u h C} (χ : Finset (Fin l)) [Nonempty Z] [Nonempty Y]

open InformationCost FiniteMenu

variable (hz : mult Y ≤ (InformationCost.pool n:ℝ)) (hu : h/u ≤ (overhead n:ℝ)^32)

include hz hu in
theorem patch_size :
    ((K.patch χ).length:ℝ) ≤ (overhead n:ℝ)^2116*(χ.card+1:ℕ) := by
  have hh : Install.work χ.card (Nat.clog 2 l) K.scene.keys.length ≤
      Install.work (χ.card+1) (Nat.clog 2 l) K.scene.keys.length :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.le_succ _))) _) _
  exact (Nat.cast_le.mpr ((K.patch_length χ).trans hh)).trans
    (Install.poly_work_height (Nat.succ_pos _) K.cardinal (Install.poly_keys K.scene hz hu))

theorem patch_ready : K.scene.Ready (K.patch χ) :=
  ⟨fun I hi => K.built.ready.1 I ((K.patch_sublist χ).subset hi),
    fun I hi => K.built.ready.2 I ((K.patch_sublist χ).subset hi)⟩

include hz hu in
theorem patch_price :
    (Schedule.cost (K.patch χ) n:ℝ) ≤ (overhead n:ℝ)^3146*(χ.card+1) := by
  have hd : K.scene.depth ≤ InformationCost.pool n :=
    (Nat.le_of_succ_le (clog_overhead (n:=n) (show 5 ≤ 64 by decide))).trans (pool_overhead n)
  refine (Install.poly_cost (n := n) rfl hd (K.patch_ready χ)).trans ?_
  refine (mul_le_mul_of_nonneg_left (K.patch_size χ hz hu) (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  rw [← mul_assoc,← pow_add,Nat.cast_add,Nat.cast_one]

variable {α ι : Type} [DecidableEq α] (L : Port (Fin l) α ι)

theorem physical_cost :
    Schedule.cost ((K.patch χ).map (fun I => (L.push I).anchor)) n =
      Schedule.cost (K.patch χ) n := by
  rw [Schedule.cost,Schedule.cost,List.map_map]
  rfl

include hz hu in
theorem physical_price :
    (Schedule.cost ((K.patch χ).map (fun I => (L.push I).anchor)) n:ℝ) ≤
      (overhead n:ℝ)^3146*(χ.card+1) :=
  (congrArg (Nat.cast : ℕ → ℝ) (K.physical_cost χ L)).trans_le (K.patch_price χ hz hu)

end
end SFM.Sparse.Canon
