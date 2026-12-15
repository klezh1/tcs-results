module

public import SFM.FrozenBankTrace
public import SFM.FrozenBankWeight

/-!
# Cost of refreshing the local primary comparison panels
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch
open BaseField BaseField.Windows FilterMesh Design.Pilots
open scoped Classical
noncomputable section

variable {L Ω : Type} [Fintype L] [Fintype Ω] {s : Budget.Scale} {n m : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row}
    {Z : Finset (Index m)} {W : E.Watch R T Z}
    {g : Ground m} (J : Projection W g) (D : Design W.current E.slot n (mesh s))
    {β : Type} [LinearOrder β] {r : Fin g.size ↪ β}
    {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
    {l : List (Finset (Fin n))} {ρ : Labels (Fin n) (Fin g.size)}
    {M : FiniteMenu.Global n} {V : Site ν f M.target l ρ J.active.layout}
    (U : V.Measurements r (Design.scale J.active E.slot))

theorem dirty_weight (hz : (Z.card:ℝ) ≤ s.p 2240000) :
    Design.Pilots.weight (fun a : D.CellSet J.active U => dirty J a.val) ≤ s.p 19100000 := by
  by_cases hc : s.p 2240064 ≤ (Fintype.card (Index m):ℝ)
  · refine (weight_cover _ (traceSites W) ?_).trans ?_
    · intro a ha y hy
      obtain ⟨h₁,h₂⟩ := at_position a hy
      exact trace_cover J a.val hc ha (D.active_width J.active U.frame a.property.1) h₁ h₂
    · refine (mul_le_mul_of_nonneg_left (trace_count W hz) (s.nn _)).trans ?_
      rw [s.mul]
      exact s.mono (by decide)
  · have hj : (univ.image J.active.layout.q).card ≤ Fintype.card (Index m) := by
      refine card_image_le.trans ?_
      rw [card_univ]
      apply Fintype.card_le_of_injective (fun i : J.active.Index => (.inr (J.delegate i) : Index m))
      exact fun _ _ h => J.delegate.injective (Sum.inr.inj h)
    refine (weight_cover _ (univ.image J.active.layout.q)
      (fun a _ _ hy => (at_position a hy).1)).trans ?_
    refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hj).trans (le_of_not_ge hc)) (s.nn _)).trans ?_
    rw [s.mul]
    exact s.mono (by decide)

end
end SFM.LiveProgress.Reset.Projection

