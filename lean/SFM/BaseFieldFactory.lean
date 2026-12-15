module

public import SFM.BaseFieldScene
public import SFM.FiniteMenuFloor

/-!
# Installing one comparison on a pair of signature quotients

Only the representatives of occupied tiles enter a calibration.
The same installation handles any target preserving each tile's order.
-/

@[expose] public section
namespace SFM.BaseField.Scene
open Finset Interleave PriceTransport Slots
noncomputable section

variable {α ι B Z X : Type} [DecidableEq α] [Fintype B] [DecidableEq B] [Fintype Z]
    {R : Scene α ι B Z} [Fintype X] [DecidableEq X]
    {P : Finset α} {L U v : List ι}

theorem install
    (h : R.Segment P (L ++ U)) (hn : L ++ U ≠ [])
    (T : RunTiles L U R.label (signature R.N R.b R.u R.q R.z) X)
    (hw : Path.Within T.r (L ++ U) v) :
    ∃ I : Instruction α ι, I.pre = P ∧ I.old = L ++ U ∧ I.newOrder = v ∧ R.Ready [I] ∧
      (∀ l w, Path.Within T.r l w → Path.Within I.tile l w) ∧
      (∀ i j, I.tile i = I.tile j ↔ T.r i = T.r j) ∧
      ∀ f : Finset α → ℝ, I.target R.atom f ≤
        8 * (R.K : ℝ) * diameter (T.padded R.D (R.C * R.u))
          (quotient R.atom P (L ++ U) T.r f) := by
  classical
  have hc : Fintype.card X ≤ R.n := by
    have he : (L ++ U).toFinset.image T.r = univ := by
      apply eq_univ_of_forall
      intro i
      obtain ⟨x,hx,hxi⟩ := T.onto i
      exact mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,hxi⟩
    rw [← card_univ,← he]
    exact card_image_le.trans ((List.toFinset_card_le _).trans h.size)
  obtain ⟨g,hz,hg,hr,hf⟩ := T.signature_stock_board R.tracks hn R.metric R.one R.separates
    h.separate R.size (R.lower.trans (le_max_right _ _)) R.upper R.levels R.aspect
  let I : Instruction α ι :=
    { pre := P
      old := L ++ U
      newOrder := v
      X := X
      tile := T.r
      distance := T.padded R.D (R.C * R.u)
      geometry := T.geometry hn R.metric R.effective.le
      depth := R.depth
      board := g
      rational := hg
      stable := hw }
  have hk : I.passes ≤ R.K := R.passes_le hc
  refine ⟨I,rfl,rfl,rfl,?_,fun _ _ e => e,fun _ _ => Iff.rfl,?_⟩
  · have hv : I.Valid R.atom R.cost R.d :=
      ⟨h.nodup,h.before,fun t ht => ⟨(hf t (g.range_of_mem _ ht)).1,hr t⟩⟩
    have hj : I.Capped R.n := ⟨R.depth_le,hz⟩
    constructor
    · intro J hJ
      rw [List.mem_singleton.mp hJ]
      exact ⟨hv,hk⟩
    · intro J hJ
      rw [List.mem_singleton.mp hJ]
      exact ⟨hj,hc⟩
  · intro f
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hk) (by norm_num))
      (diameter_nonneg _ _ (T.padded_metric R.metric R.effective.le).nonneg)

end
end SFM.BaseField.Scene
