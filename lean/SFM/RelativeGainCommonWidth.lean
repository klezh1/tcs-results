module

public import SFM.EpochCountsCharged

/-!
# The reset invoice for common comparisons

A repair is needed up through the last period carrying a stored field.
This can be larger than the period at the cutoff for deterministic
purchases. The same counting proof has sufficient slack.
-/

@[expose] public section
namespace SFM
open Finset Budget RestrictionAudit InformationCost Repair
open CenterUpdate.Host.Epoch (mesh)
open EpochCounts (Grid)
open scoped Classical
noncomputable section

variable {n : ℕ} {s : Scale}

theorem InformationCost.Large.common_width (h : Large s n) {α : Type*}
    {Z : Finset α} {width : ℕ} (hZ : (Z.card : ℝ) ≤ s.p 2240000)
    (hR : (width:ℝ) * Dyadic.unit (CenterUpdate.Host.Epoch.mesh s) ≤ s.p (-10000000)) :
    ((4 * (Z.card * (jumpCap s + 5*width)) : ℕ) : ℝ) ≤ s.p 24277590 := by
  have hw : (width:ℝ) ≤ s.p 22000384 := by
    apply le_of_mul_le_mul_right _ (s.positive (-32000384))
    rw [s.mul,show (22000384:ℤ) + -32000384 = -10000000 by decide]
    exact (mul_le_mul_of_nonneg_left (Dyadic.choose s).choose_spec.lower
      (Nat.cast_nonneg width)).trans hR
  have hj : (jumpCap s:ℝ) ≤ s.p 22000384 :=
    (le_add_of_nonneg_right zero_le_one).trans
      ((jump_price s ((show 8194 ≤ 2^20 by decide).trans (overhead_min n))).trans
        ((mul_le_mul_of_nonneg_right h.unit_cost (s.nn 640384)).trans
          ((s.mul _ _).trans_le (s.mono (by decide)))))
  have ht : (jumpCap s:ℝ) + 5 * width ≤ 6 * s.p 22000384 := by
    linarith only [hj,hw]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hZ ht (by positivity) (s.nn _))
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [show 4 * (s.p 2240000 * (6 * s.p 22000384)) =
    24 * (s.p 2240000 * s.p 22000384) by ring,s.mul]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (24:ℝ) ≤ 32) (s.nn _)).trans
    (s.step_le (by decide))

namespace CenterUpdate.Host.Epoch.Watch
open Finset Budget RestrictionAudit Repair Repair.Dyadic BaseField InformationCost
open Sparse.Parity Sparse.Parity.Local
open scoped Classical
open FilterPilot

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Scale} {n m l : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    (W : E.Watch R T Z) (Y : E.Watch R' T' Z')

theorem common_reprice_bound (h : Large s n) (hZ : Z ⊆ Z') (hz : (Z'.card : ℝ) ≤ s.p 2240000)
    (hm : s.p 2240064 ≤ (Fintype.card (Index m) : ℝ)) (p : Fin 2)
    {d : ℕ} {r : ℝ} (hp : 0 < r) (hr : r = 4 * (d:ℝ) * unit (mesh s))
    (hf : r ≤ s.p (-10000000)) (l : ℕ) :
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
  refine (Nat.cast_le.mpr (Nat.mul_le_mul_left 4 hb)).trans (h.common_width hz ?_)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact hr.symm.trans_le hf

variable {α : Type} [Fintype α] [DecidableEq α]

theorem common_reprice_load (P : Y.current.Active α) (p : Fin 2)
    (h : Large s n) (hZ : Z ⊆ Z') (hz : (Z'.card : ℝ) ≤ s.p 2240000)
    {d : ℕ} {r : ℝ} {φ : P.Index → ℝ}
    (B : Bands P.layout.q φ l d r (Dyadic.unit (mesh s)))
    (hf : r ≤ s.p (-10000000)) :
    (rowLoad P.layout r p (W.reprice Y r p (l:=l)) : ℝ) ≤ s.p 24277590 := by
  rcases le_total (s.p 2240064) (Fintype.card (Index m) : ℝ) with hm|hm
  · exact (Nat.cast_le.mpr (rowLoad_width P.layout p B _)).trans
      (W.common_reprice_bound Y h hZ hz hm p B.positive B.period hf l)
  have hs : univ.image P.layout.q ⊆ univ.image Y.current.q := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨P.mark i,mem_univ _,rfl⟩
  exact (Nat.cast_le.mpr ((rowLoad_total P.layout p B.positive _).trans
    ((card_le_card hs).trans (card_image_le.trans (card_univ.le))))).trans
      (hm.trans (s.mono (by decide)))

theorem common_charged_load (P : Y.current.Active α) (p : Fin 2)
    (h : Large s n) (hZ : Z ⊆ Z') (hz : (Z'.card : ℝ) ≤ s.p 2240000)
    {d : ℕ} {r : ℝ} {φ : P.Index → ℝ}
    (B : Bands P.layout.q φ l d r (Dyadic.unit (mesh s)))
    (hf : r ≤ s.p (-10000000)) :
    (rowLoad P.layout r p (W.charged Y r p (l:=l)) : ℝ) ≤ s.p 24277590 := by
  have he (w : Rows l) (hw : w ∈ (univ.filter (W.charged Y r p) : Finset (Rows l)))
      (ht : w ∉ (univ.filter (W.reprice Y r p) : Finset (Rows l))) :
      rowSites P.layout r p w = 0 := by
    have hf' := (mem_filter.mp hw).2.resolve_left
      (fun h => ht (mem_filter.mpr ⟨mem_univ _,h⟩))
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨i,hi,rfl⟩ := (Runs.mem_occupied P.layout.q).mp hy
    exact hf'.not_ge (((mem_block P.layout i).mp hi).1.trans (B.positions i).1.2)
  refine le_trans ?_ (W.common_reprice_load Y P p h hZ hz B hf)
  apply Nat.cast_le.mpr
  have hsub : (univ.filter (W.reprice Y r p) : Finset (Rows l)) ⊆
      univ.filter (W.charged Y r p) :=
    fun _ hh => mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp hh).2⟩
  exact (sum_subset hsub he).symm.le

end CenterUpdate.Host.Epoch.Watch
end
end SFM
