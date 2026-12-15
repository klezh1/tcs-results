module

public import SFM.FiniteMenuBirthTrack

/-!
# Constant angles require only the installed cuts

All live labels lie strictly between the two pin positions. The first
and final integer cuts therefore also implement thresholds below zero
and above one. Translating a constant angle gives nested masks, so all
four corners are already present.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection
open Finset Budget RestrictionAudit Repair.Dyadic RelativeGain Widths
open scoped Classical
noncomputable section

variable {L Ω γ K : Type} [Fintype L] [Fintype Ω] [Fintype γ] [DecidableEq γ]
  {s : Scale} {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω}
  {R T : E.Row} {Z : Finset (Index m)} {W : E.Watch R T Z} {g : Ground m}
  (J : Projection W g) (ρ : Labels γ (Fin m)) (x : Repair.Layout (Fin m) K)

theorem cut_real (hx : x.pos = W.position) (t : ℝ) :
    Masks.project (compose ρ g.labels) J.active.layout.A (upperSet J.active.layout.q t) ∈
      Repair.cuts (expand ρ ∅) (blocks ρ) (size (mesh s)) x := by
  let j := max 1 (min (size (mesh s)) ⌈t / unit (mesh s)⌉₊)
  have hj : j ∈ Icc 1 (size (mesh s)) := by
    have := size_pos (mesh s)
    rw [mem_Icc]
    unfold j
    omega
  refine mem_image.mpr ⟨j,hj,?_⟩
  rw [Repair.cut,physical_expansion,Masks.project,expand_compose,← J.names_expand]
  apply congrArg (expand ρ)
  ext a
  rw [Repair.mem_above,hx,mem_expand]
  cases ha : g.labels a with
  | inl b =>
    rw [J.pin_pos ha,names,ha]
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    cases b <;> simp [RestrictionAudit.selected,hu,show ¬j ≤ 0 by omega]
  | inr i =>
    rw [J.names_eq ha]
    change j ≤ W.position a ↔ J.active.atom i ∈ upperSet J.active.layout.q t
    rw [mem_upperSet,J.q_label ha,← W.physical,← div_le_iff₀ (unit_pos (mesh s)),
      ← Nat.ceil_le]
    have he := J.pos_eq (label_iff.mpr ha)
    have hi := J.interior i
    unfold j
    omega

theorem pin_cut (hx : x.pos = W.position) :
    Masks.project (compose ρ g.labels) J.active.layout.A ∅ ∈
      Repair.cuts (expand ρ ∅) (blocks ρ) (size (mesh s)) x := by
  have hh : upperSet J.active.layout.q 2 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i h => ?_
    exact (by norm_num : ¬ (2:ℝ) ≤ 1) ((mem_upperSet _ _ _).mp h |>.trans
      (J.active.layout.hi i))
  rw [← hh]
  exact J.cut_real ρ x hx 2

theorem flat_cuts (hx : x.pos = W.position) (φ : J.active.Index → ℝ)
    {c : ℝ} (hc : ∀ i, φ i = c) :
    Repair.primary J.active.layout.q φ
      (Masks.project (compose ρ g.labels) J.active.layout.A) ⊆
        Repair.cuts (expand ρ ∅) (blocks ρ) (size (mesh s)) x := by
  intro U hu
  rcases mem_insert.mp hu with h | h
  · rw [h]
    exact J.pin_cut ρ x hx
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp h
  have e₁ : upperSet (J.active.layout.q + φ) t = upperSet J.active.layout.q (t-c) := by
    ext i
    rw [mem_upperSet,mem_upperSet,Pi.add_apply,hc,sub_le_iff_le_add]
  have e₂ : upperSet (J.active.layout.q - φ) t = upperSet J.active.layout.q (t+c) := by
    ext i
    rw [mem_upperSet,mem_upperSet,Pi.sub_apply,hc,le_sub_iff_add_le]
  have hm {u v : ℝ} (h : u ≤ v) : upperSet J.active.layout.q v ⊆ upperSet J.active.layout.q u :=
    fun i hi => (mem_upperSet _ _ _).mpr (h.trans ((mem_upperSet _ _ _).mp hi))
  rw [e₁,e₂,Repair.four] at ht
  rcases le_total (t-c) (t+c) with h | h
  · rw [inter_eq_right.mpr (hm h),union_eq_left.mpr (hm h)] at ht
    have h₁ := J.cut_real ρ x hx (t-c)
    have h₂ := J.cut_real ρ x hx (t+c)
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · rw [inter_eq_left.mpr (hm h),union_eq_right.mpr (hm h)] at ht
    have h₁ := J.cut_real ρ x hx (t-c)
    have h₂ := J.cut_real ρ x hx (t+c)
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption

end
end SFM.CenterUpdate.Host.Epoch.Projection
