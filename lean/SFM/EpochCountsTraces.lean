module

public import SFM.EpochCountsStrict
public import SFM.RelativeGainSlotScale
public import SFM.CenterUpdateMotion

/-!
# Paid and reusable sparse pilot windows at a reset

In a small alphabet every position can be bought again. In the remaining
case buy precisely those windows failing the shared marked-trace test.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Watch
open Finset Budget RestrictionAudit Repair Repair.Dyadic BaseField InformationCost
open Sparse.Parity Sparse.Parity.Local
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Scale} {n m l : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    (W : E.Watch R T Z) (Y : E.Watch R' T' Z')

def reprice (r : ℝ) (p : Fin 2) (u : Rows l) :=
  (Fintype.card (Index m) : ℝ) < s.p 2240064 ∨ ¬ ∀ x ∈ Y.moved,
    (W.current.q (.inr x) < Windows.lo r (number p u) - r/4 ∧
      Y.current.q (.inr x) < Windows.lo r (number p u) - r/4) ∨
    (Windows.hi r (number p u) + r/4 ≤ W.current.q (.inr x) ∧
      Windows.hi r (number p u) + r/4 ≤ Y.current.q (.inr x))

theorem reprice_bound (h : Large s n) (hZ : Z ⊆ Z') (hz : (Z'.card : ℝ) ≤ s.p 2240000)
    (hm : s.p 2240064 ≤ (Fintype.card (Index m) : ℝ)) (p : Fin 2)
    {d : ℕ} {r : ℝ} (hp : 0 < r) (hr : r = 4 * (d:ℝ) * unit (mesh s))
    (hf : r ≤ s.p (-11000000)) (l : ℕ) :
    ((((univ : Finset (Rows l)).filter (W.reprice Y r p)).card * (4 * (4*d)) : ℕ) : ℝ) ≤
      s.p 24277590 := by
  let x : Repair.Layout (Fin m) Unit := ⟨W.position,fun _ => ()⟩
  let y : Repair.Layout (Fin m) Unit := ⟨Y.position,fun _ => ()⟩
  obtain ⟨A,B,hc⟩ := W.motion Y hZ (x := x) (y := y) rfl rfl
    (fun _ _ => rfl) (A := 0) (B := 0) (C := 0) (D := 0)
  have hs : (univ : Finset (Rows l)).filter (W.reprice Y r p) ⊆ dirty Z' A B p d l := by
    intro u hu
    by_contra hnot
    apply ((mem_filter.mp hu).2.resolve_left hm.not_gt)
    intro i hi
    have ht : segment (W.position i) (Y.position i) ⊆
        Z'.biUnion fun j => segment (A j) (B j) :=
      fun _ he => hc.cover (mem_biUnion.mpr ⟨i,hi,he⟩)
    have hv := clean_strict Z' A B p hnot ht (Dyadic.unit_pos _) hr
    rw [W.physical,Y.physical] at hv
    exact hv
  have hd : 0 < d := by
    by_contra! hzero
    simp [hr,Nat.eq_zero_of_le_zero hzero] at hp
  have hb := (Nat.mul_le_mul_right (4*d) (card_le_card hs)).trans
    (dirty_count Z' A B p hd hc.span)
  rw [mul_left_comm]
  refine (Nat.cast_le.mpr (Nat.mul_le_mul_left 4 hb)).trans (h.jump_width hz ?_)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact hr.symm.trans_le hf

end
end SFM.CenterUpdate.Host.Epoch.Watch
