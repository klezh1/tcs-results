module

public import SFM.FiniteMenuRowPrice
public import SFM.FiniteMenuSlotNames
public import SFM.LiveProgressPhase
public import SFM.SparseBoardDesign
public import SFM.RelativeGainSlotScale

/-!
# Reset cost for a fixed small-radius slot

Only the old and new physical row addresses enter the difference.
One common cover of the moved birth coordinates works simultaneously
for every period and every field in the slot.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch Sparse
open Sparse.Parity Sparse.Parity.Local Repair.Dyadic InformationCost
open scoped Classical
noncomputable section

variable {L Ω γ : Type} [Fintype L] [Fintype Ω] [Fintype γ] [DecidableEq γ]
    {s : Budget.Scale} {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω}
    {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')
    {k k' : E.SlotIndex} (D : Design W.current k n (mesh s))
    (D' : Design Y.current k' n (mesh s))
    (ρ : Labels γ (Fin m))

theorem positioned :
    Positioned J.names J.active.layout.q W.position (unit (mesh s)) := by
  intro a
  cases h : g.labels a with
  | inl b =>
    rw [J.pin_pos h,Projection.names,h]
    cases b <;> simp [size_unit]
  | inr i =>
    rw [J.names_eq h,Sum.elim_inr,J.q_label h,W.physical]

theorem traced {A B : Index m → ℕ}
    (hZ : Z ⊆ Z')
    (hc : ∀ i ∈ Y.moved, Repair.segment (W.position i) (Y.position i) ⊆
      Z'.biUnion fun j => Repair.segment (A j) (B j))
    (w : E.SlotIndex) (he : W.current.G.outside w = Y.current.G.outside w)
    (hd : D.sheets.depth w = D'.sheets.depth w)
    (t : FieldIndex n (Fintype.card (Index m)))
    (u : ℕ) (hu : u < count (slope (Index m) (mesh s))
      (BaseField.span (unit (mesh s)) (D.sheets.depth w)) (W.current.G.factor w) t.1) :
    Track J.names J.active.layout.q
      (angles (slope (Index m) (mesh s)) (fraction (Index m) n) (unit (mesh s))
        (D.sheets.depth w) (D.sheets.data w) t (lift J.active) u) W.position
      J'.names J'.active.layout.q
      (angles (slope (Index m) (mesh s)) (fraction (Index m) n) (unit (mesh s))
        (D'.sheets.depth w) (D'.sheets.data w) t (lift J'.active) u) Y.position Z' A B := by
  intro a
  by_cases ha : a ∈ Y.moved
  · exact Or.inr (hc _ ha)
  obtain ⟨hp,_,_,hz⟩ := W.unexposed Y hZ ha
  obtain ⟨i,hi⟩ := J.available (fun h => hz (hZ h))
  obtain ⟨j,hj⟩ := J'.available hz
  exact Or.inl (record_eq J J' hp hi hj
    (same_phase J J' D D' w (fun _ => he) hd t hZ ha hi hj u hu))

theorem fine_sheet (h : Large s n) (hZ : Z ⊆ Z') (hz : (Z'.card:ℝ) ≤ s.p 2240000)
    (w : E.SlotIndex) (he : W.current.G.outside w = Y.current.G.outside w)
    (hd : D.sheets.depth w = D'.sheets.depth w)
    (hr : W.current.G.factor w ≤ s.p (-11000000))
    (t : FieldIndex n (Fintype.card (Index m))) :
    ((((survey J' D' (w,t)).sheet (project J' ρ)) \
        ((survey J D (w,t)).sheet (project J ρ))).card : ℝ) ≤
      (overhead n : ℝ)^2 * s.p 24277590 := by
  let x : Repair.Layout (Fin m) Unit := ⟨W.position,fun _ => ()⟩
  let y : Repair.Layout (Fin m) Unit := ⟨Y.position,fun _ => ()⟩
  obtain ⟨A,B,hm⟩ := W.motion Y hZ (x := x) (y := y) rfl rfl
    (fun _ _ => rfl) (A := 0) (B := 0) (C := 0) (D := 0)
  have hc : ∀ i ∈ Y.moved, Repair.segment (W.position i) (Y.position i) ⊆
      Z'.biUnion fun j => Repair.segment (A j) (B j) :=
    fun i hi _ ht => hm.cover (mem_biUnion.mpr ⟨i,hi,ht⟩)
  have hg : (Fintype.card (D.Groups (w,t)):ℝ) ≤ (overhead n : ℝ)^2 := by
    exact_mod_cast (Strips.group_count (G := W.current.G)
      (a := slope (Index m) (mesh s)) (ζ := unit (mesh s)) (d := D.sheets.depth) (w,t))
  rw [project_eq,project_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hg (s.nn _))
  refine Plan.sheet_price (survey J D (w,t)) ρ (survey J' D' (w,t))
    (all_names J) (all_names J') (positioned J) (positioned J') ?_ ?_ ?_
    (traced J J' D D' hZ hc w he hd t) hm.span ?_
  · exact congrArg (fun b => count (slope (Index m) (mesh s))
      (BaseField.span (unit (mesh s)) b) (W.current.G.factor w) t.1) hd
  · exact congrArg (fun b => quarter (b+t.1)) hd
  · exact congrArg (fun b => period (unit (mesh s)) (b+t.1)) hd
  · intro j hj
    have hv := (D.sheets.grid w).period_le (j := t.1) (Design.half_slope _ _) hj
    have hq : ((4*quarter (D.sheets.depth w+t.1) j : ℕ):ℝ) * unit (mesh s) ≤
        s.p (-11000000) := by
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact (D.sparseBands J.active (w,t) (⟨j,hj⟩,0)).period.symm.trans_le (hv.trans hr)
    exact h.jump_width hz hq

end
end SFM.LiveProgress.Reset.Projection
