module

public import SFM.FiniteMenuPrimaryTrack

/-!
# Reusing old primary measurements after motion

For a clean half-tick both physical masks agree, including their
intersection and union. The old measurement at that tick is available
even if the tick was not an old breakpoint.
-/

@[expose] public section
namespace SFM.FiniteMenu.PrimaryTrack
open Finset Widths Folds RestrictionAudit Repair
open scoped Classical
noncomputable section

variable {β ι ι' γ K η : Type} [Fintype β] [DecidableEq β]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype γ] [DecidableEq γ] {δ : ℝ} {N H : ℕ}
  (B : PrimaryTrack β ι' δ N H) (A : PrimaryTrack β ι δ N H)
  (ρ : Labels γ β)

theorem agree {t : ℝ} (he : ∀ b a, A.yes b t a ↔ B.yes b t a) :
    A.corners ρ t = B.corners ρ t := by
  have hs (b) : RestrictionAudit.expand A.label (upperSet (A.score b) t) =
      RestrictionAudit.expand B.label (upperSet (B.score b) t) := by
    ext a
    rw [A.cut,B.cut,he]
  have h₁ := hs true
  have h₂ := hs false
  simp only [score, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
  simp only [corners,Repair.four,proj,RestrictionAudit.expand_inter,
    RestrictionAudit.expand_union,h₁,h₂]

variable {x y : Repair.Layout β K} {Z : Finset β} {C : Finset η}
  {a b : η → ℕ} {u : Reset} {l : List (Finset γ)}

theorem clean (hh : 0 < H) (hx : x.pos = A.pos) (hy : y.pos = B.pos)
    (hm : Program.Motion u x y Z C a b)
    (he : ∀ i ∉ Z, ∀ c t, A.yes c t i ↔ B.yes c t i)
    {k : ℤ} (hk : k ∈ Footprint.halo H 0 N)
    (ht : k ∉ Footprint.dirty C a b H) :
    B.corners ρ (k*δ) ⊆ A.stock ρ := by
  refine Eq.subset ?_ |>.trans (A.covered ρ (k*δ))
  symm
  refine agree B A ρ fun c => Footprint.stable C a b hh ht hm.cover _ _
    (fun i hi => he i hi _ _) ?_ ?_
  · rw [hx]
    exact A.around hk c
  · rw [hy]
    exact B.around hk c

theorem refresh (hh : 0 < H) (hx : x.pos = A.pos) (hy : y.pos = B.pos)
    (hm : Program.Motion u x y Z C a b)
    (he : ∀ i ∉ Z, ∀ c t, A.yes c t i ↔ B.yes c t i)
    (hp : A.stock ρ ⊆ l.toFinset) :
    (fresh l (B.stock ρ)).length ≤ 4 * (u.marks * (2*u.jump+2*H+1)) + 1 := by
  let D := Footprint.dirty C a b H
  let T := D.biUnion (fun k => B.corners ρ (k*δ))
  have hd : D.card ≤ u.marks * (2*u.jump+2*H+1) :=
    (Footprint.count C a b hm.span).trans (Nat.mul_le_mul_right _ hm.marks)
  have ht : T.card ≤ 4 * D.card := by
    rw [mul_comm]
    exact per_reader fun k _ => four_card _ _ _
  refine (fresh_bound hp).trans ?_
  have hs : B.stock ρ \ A.stock ρ ⊆ insert (B.proj ρ ∅) T := by
    intro q hq
    obtain ⟨h,h'⟩ := mem_sdiff.mp hq
    rcases mem_insert.mp h with h | h
    · exact mem_insert.mpr (.inl h)
    obtain ⟨t,ht,hq⟩ := mem_biUnion.mp h
    obtain ⟨k,rfl,hk⟩ := B.indexed ht
    by_cases hd : k ∈ D
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨k,hd,hq⟩)
    exact (h' (B.clean A ρ hh hx hy hm he hk hd hq)).elim
  exact (card_le_card hs).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (ht.trans (Nat.mul_le_mul_left _ hd)) _))

end
end SFM.FiniteMenu.PrimaryTrack
