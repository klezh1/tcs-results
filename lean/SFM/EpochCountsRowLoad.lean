module

public import SFM.EpochCountsSites
public import SFM.InternalPriceGeometry

/-!
# The complete small-period charge

This counts the actual rounded positions on the new ground, using the
same test that leaves the remaining rows available for reuse.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Watch
open Finset Budget RestrictionAudit Repair Repair.Dyadic BaseField InformationCost
open Sparse.Parity
open scoped Classical
noncomputable section

variable {L Ω α : Type} [Fintype L] [Fintype Ω] [Fintype α] [DecidableEq α]
    {s : Scale} {n m l : ℕ}
    {E : Host.Epoch s n (Index m) L Ω} {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    (W : E.Watch R T Z) (Y : E.Watch R' T' Z')

theorem reprice_load (P : Y.current.Active α) (p : Fin 2)
    (h : Large s n) (hZ : Z ⊆ Z') (hz : (Z'.card : ℝ) ≤ s.p 2240000)
    {d : ℕ} {r : ℝ} {φ : P.Index → ℝ}
    (B : Bands P.layout.q φ l d r (Dyadic.unit (mesh s)))
    (hf : r ≤ s.p (-11000000)) :
    (rowLoad P.layout r p (W.reprice Y r p (l:=l)) : ℝ) ≤ s.p 24277590 := by
  rcases le_total (s.p 2240064) (Fintype.card (Index m) : ℝ) with hm|hm
  · exact (Nat.cast_le.mpr (rowLoad_width P.layout p B _)).trans
      (W.reprice_bound Y h hZ hz hm p B.positive B.period hf l)
  have hs : univ.image P.layout.q ⊆ univ.image Y.current.q := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨P.mark i,mem_univ _,rfl⟩
  exact (Nat.cast_le.mpr ((rowLoad_total P.layout p B.positive _).trans
    ((card_le_card hs).trans (card_image_le.trans (card_univ.le))))).trans
      (hm.trans (s.mono (by decide)))

end
end SFM.CenterUpdate.Host.Epoch.Watch
