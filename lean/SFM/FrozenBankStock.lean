module

public import SFM.FrozenBankQuiet

/-!
# Exact preservation of the physical primary addresses

Equality of every threshold test suffices. The two temporary grounds
can have different enumeration types, and the breakpoints of the two
profiles need not be compared. The pinned prefix is checked separately.
-/

@[expose] public section
noncomputable section
namespace SFM.FiniteMenu.PrimaryTrack
open Finset RestrictionAudit
open scoped Classical

variable {β ι ι' γ : Type} [Fintype β] [DecidableEq β]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype γ] [DecidableEq γ] {δ : ℝ} {N H : ℕ}
  (A : PrimaryTrack β ι δ N H) (B : PrimaryTrack β ι' δ N H)
  (ρ : Labels γ β)

theorem stock_same (hp : A.proj ρ ∅ = B.proj ρ ∅)
    (he : ∀ b t a, A.yes b t a ↔ B.yes b t a) : A.stock ρ = B.stock ρ := by
  have hc (t : ℝ) : A.corners ρ t = B.corners ρ t :=
    B.agree A ρ (fun b ↦ he b t)
  apply Subset.antisymm
  · intro q hq
    rcases mem_insert.mp hq with h | h
    · exact mem_insert.mpr (Or.inl (h.trans hp))
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp h
    exact (B.covered ρ t) ((hc t).subset ht)
  · intro q hq
    rcases mem_insert.mp hq with h | h
    · exact mem_insert.mpr (Or.inl (h.trans hp.symm))
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp h
    exact (A.covered ρ t) ((hc t).symm.subset ht)

end SFM.FiniteMenu.PrimaryTrack

namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch BaseField Repair.Dyadic
open scoped Classical

variable {L Ω γ : Type} [Fintype L] [Fintype Ω] [Fintype γ] [DecidableEq γ]
    {s : Budget.Scale} {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω}
    {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')
    {k k' : E.SlotIndex} (D : Design W.current k n (mesh s))
    (D' : Design Y.current k' n (mesh s))
    (ρ : Labels γ (Fin m))

theorem pins_physical (hp : W.position = Y.position) :
    expand J.names ∅ = expand J'.names ∅ := by
  ext i
  have hm : ∀ (H : Type) [DecidableEq H] (x : Bool ⊕ H),
      RestrictionAudit.selected (∅ : Finset H) x ↔ x = .inl true := by
    intro H _ x
    cases x <;> simp [RestrictionAudit.selected]
  rw [mem_expand,mem_expand,hm,hm]
  have hn := pinned_same J J' hp i true
  unfold Projection.names
  cases hl : g.labels i <;> cases hr : g'.labels i <;> simp [hl,hr] at hn ⊢ <;> tauto

theorem quiet_profile (hp : W.position = Y.position) (hZ : Z = Z')
    (hb : ∀ j z i, (D.bank j).raw z i = (D'.bank j).raw z i)
    (dir : FoldIndex m s) : profile J D ρ dir = profile J' D' ρ dir := by
  unfold profile
  rw [← J.track_stock _ (narrow J D dir) (aligned_fold J D dir),
    ← J'.track_stock _ (narrow J' D' dir) (aligned_fold J' D' dir)]
  apply FiniteMenu.PrimaryTrack.stock_same
  · exact congrArg (expand ρ) (pins_physical J J' hp)
  intro b t a
  change ((J.names a).elim _ _ : Prop) ↔ ((J'.names a).elim _ _ : Prop)
  cases hi : g.labels a with
  | inl c =>
    have hj := (pinned_same J J' hp a c).mp hi
    simp only [Projection.names,hi,hj,Sum.map_inl,id_eq,Sum.elim_inl]
  | inr i =>
    cases hj : g'.labels a with
    | inl c =>
      exact (Sum.inr_ne_inl (hi.symm.trans ((pinned_same J J' hp a c).mpr hj))).elim
    | inr j =>
      have hq : J.active.layout.q (J.active.atom i) = J'.active.layout.q (J'.active.atom j) := by
        rw [J.q_label hi,J'.q_label hj,← W.physical,← Y.physical,hp]
      have hf : fold J D dir (J.active.atom i) = fold J' D' dir (J'.active.atom j) := by
        simp only [fold,Windows.pull,angle,Function.comp_apply]
        rw [quiet_raw J J' D D' hZ hb hi hj]
      rw [J.names_eq hi,J'.names_eq hj,Sum.elim_inr,Sum.elim_inr]
      change t ≤ (if b then J.active.layout.q + fold J D dir else
        J.active.layout.q - fold J D dir) (J.active.atom i) ↔
        t ≤ (if b then J'.active.layout.q + fold J' D' dir else
        J'.active.layout.q - fold J' D' dir) (J'.active.atom j)
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte,Pi.add_apply,Pi.sub_apply,hq,hf]

theorem quiet_bank (hp : W.position = Y.position) (hZ : Z = Z')
    (hb : ∀ j z i, (D.bank j).raw z i = (D'.bank j).raw z i) :
    primaryBank J D ρ = primaryBank J' D' ρ :=
  congrArg (univ.biUnion ·) (funext (quiet_profile J J' D D' ρ hp hZ hb))

end SFM.LiveProgress.Reset.Projection
end
