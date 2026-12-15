module

public import SFM.CenterUpdateLattice
public import SFM.RepairTieSlice
public import SFM.RepairPriceGeometry

/-!
# Physical order masks after temporary pinning

A single sequence of integer positions on the birth coordinates
implements the masked orders on every current label. The two fixed
values are represented by the boundary positions. Quotient
normalization subtracts exactly the original value at the pinned
prefix, including the older permanent pins.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection
open Finset Budget RestrictionAudit Repair Repair.Dyadic Repair.Phases
open PriceTransport LiveProgress MeasuredSample
open scoped Classical
noncomputable section

variable {L Ω I γ : Type} [Fintype L] [Fintype Ω] [Fintype γ] {s : Budget.Scale}
    {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m} (J : Projection W g)
    (K : ℕ) (u : I → Fin m → ℝ) (v : I → Fin g.size → ℝ)

include J

theorem collapse (hf : ∀ a i, label g a = some i → ∀ k, u k a = v k i) :
    (Scores.ordered K (unit (mesh s)) W.position u).Collapse
      (Scores.ordered K (unit (mesh s)) (W.position ∘ g.rep) v) (size (mesh s)) (label g) := by
  refine ⟨fun i => ⟨_,selected g i⟩,fun _ _ h => J.pos_eq h,?_,?_,J.interior,rfl,rfl⟩
  · rintro a i h (_ | ⟨b,k⟩)
    · simp only [Scores.ordered,Mesh.normalize,Pi.smul_apply,score,Scores.center,
        Function.comp_apply,J.pos_eq h]
    cases b <;> simp only [Scores.ordered,Mesh.normalize,Pi.smul_apply,score,Scores.center,
      Pi.add_apply,Pi.sub_apply,Function.comp_apply,J.pos_eq h,hf a i h]
  · intro a h
    change W.position a = 0 ∨ W.position a = size (mesh s)
    cases ha : g.labels a with
    | inl b => cases b <;> simp [J.pin_pos ha]
    | inr i => simp [label,ha] at h

omit J in
def extend (g : Ground m) (v : I → Fin g.size → ℝ) (k : I) (i : Fin m) :=
  (label g i).elim 0 (v k)

theorem projected_scores :
    (Scores.ordered K (unit (mesh s)) W.position (extend g v)).Collapse
      (Scores.ordered K (unit (mesh s)) (W.position ∘ g.rep) v) (size (mesh s)) (label g) :=
  J.collapse K _ _ (fun _ _ h _ => by simp [extend,h])

theorem expand_lift (U : Finset (Fin g.size)) :
    (Scores.ordered K (unit (mesh s)) W.position u).lift (size (mesh s)) (label g) U =
      expand g.labels U := by
  ext i
  rw [Scores.mem_lift,mem_expand]
  change W.position i = size (mesh s) ∨ (∃ j ∈ U, label g i = some j) ↔ _
  cases hi : g.labels i with
  | inl b =>
    have ht := (size_pos (mesh s)).ne'
    cases b <;> simp [J.pin_pos hi,label,hi,RestrictionAudit.selected,ht.symm]
  | inr j =>
    have hh := label_iff.mpr hi
    have ht := (J.interior j).2.ne
    simp [J.pos_eq hh,ht,hh,RestrictionAudit.selected]

theorem quotient (ρ : Labels γ (Fin m)) (f : Table γ) :
    Tie.quotient (Scores.ordered K (unit (mesh s)) W.position u)
      (size (mesh s)) (label g) (expand ρ) f = RestrictionAudit.table (compose ρ g.labels) f := by
  funext U
  rw [Tie.quotient,J.expand_lift,J.expand_lift,RestrictionAudit.table,
    expand_compose,expand_compose]

end
end SFM.CenterUpdate.Host.Epoch.Projection
