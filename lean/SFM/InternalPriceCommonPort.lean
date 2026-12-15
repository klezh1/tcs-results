module

public import SFM.InternalPricePatchPrice

/-! # Full calibration of the retained ordinal comparisons at a physical port -/

@[expose] public section
namespace SFM.Sparse.Canon
open Finset BaseField BaseField.Slots BaseField.Scene Repair Interleave InternalPrice
open scoped Classical
noncomputable section

variable {s : Budget.Scale} {Y Z : Type} [Fintype Y] [Fintype Z]
    {n N l : ℕ} {a b u h C : ℝ} (K : Canon s Y Z n N l a b u h C)
    {K' : Canon s Y Z n N l a b u h C} (χ : Finset (Fin l)) [Nonempty Z] [Nonempty Y]

open InformationCost FiniteMenu

variable {α ι : Type} [DecidableEq α] (L : Port (Fin l) α ι)

def projected := K.design.acts.map (fun I => (L.push I).anchor)

theorem projected_steps (hn : Large s n) (I : Instruction α ι) (hi : I ∈ K.projected L) :
    Fintype.card I.X * I.passes + 2 ≤ n^64 ∧ I.Capped n := by
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hi
  obtain ⟨hc,hx⟩ := K.built.ready.2 J hJ
  have hd : K.scene.depth ≤ InformationCost.pool n :=
    (Nat.le_of_succ_le (clog_overhead (n:=n) (show 5 ≤ 64 by decide))).trans (pool_overhead n)
  have hp : (J.passes:ℝ) ≤ s.p 1 :=
    (Nat.cast_le.mpr ((K.built.ready.1 J hJ).2)).trans
      ((Install.poly_passes (n:=n) rfl hd).trans (hn.cost _ (by decide)))
  exact ⟨Install.steps (I:=J) hn.actual hx hp,hc⟩

theorem projected_price (hz : mult Y ≤ (InformationCost.pool n:ℝ))
    (hu : h/u ≤ (overhead n:ℝ)^32) :
    let t := (overhead n:ℝ)^3146 * K.scene.positions (List.finRange l)
    ((K.projected L).length:ℝ) ≤ t ∧
    (Schedule.cost (K.projected L) n:ℝ) ≤ t := by
  intro t
  have hk := (K.scene.positions_le (List.finRange l)).trans
    (List.length_finRange.le.trans K.cardinal)
  have hl : (K.design.acts.length:ℝ) ≤ (overhead n:ℝ)^2116 *
      K.scene.positions (List.finRange l) := by
    rcases Nat.eq_zero_or_pos (K.scene.positions (List.finRange l)) with h0|h0
    · rw [K.built.empty h0,List.length_nil,h0,Nat.cast_zero,mul_zero]
    exact (Nat.cast_le.mpr K.built.length).trans
      (Install.poly_work h0 hk (Install.poly_keys K.scene hz hu))
  have hd : K.scene.depth ≤ InformationCost.pool n :=
    (Nat.le_of_succ_le (clog_overhead (n:=n) (show 5 ≤ 64 by decide))).trans (pool_overhead n)
  have hc : Schedule.cost (K.projected L) n = Schedule.cost K.design.acts n := by
    rw [Schedule.cost,Schedule.cost,projected,List.map_map]
    rfl
  rw [hc,projected,List.length_map]
  refine ⟨hl.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (overhead_real _) (by decide)) (Nat.cast_nonneg _)),?_⟩
  refine (Install.poly_cost (n:=n) rfl hd K.built.ready).trans
    ((mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_)
  rw [← mul_assoc,← pow_add]

end
end SFM.Sparse.Canon
