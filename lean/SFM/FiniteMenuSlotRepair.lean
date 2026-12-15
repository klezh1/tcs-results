module

public import SFM.FiniteMenuSlotTrace
public import SFM.FiniteMenuSlotQuiet

/-!
# A deterministic sparse survey across successive resets

The large-radius case pays every occupied row from the support bound.
For smaller radii the trace bound covers all changed addresses even
when the temporary grounds at the two observations differ.
-/

@[expose] public section
noncomputable section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch Sparse InformationCost
open scoped Classical

variable {L Ω γ : Type} [Fintype L] [Fintype Ω] [Fintype γ] [DecidableEq γ]
    {s : Budget.Scale} {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω}
    {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')
    {k k' : E.SlotIndex} (D : Design W.current k n (mesh s))
    (D' : Design Y.current k' n (mesh s))
    (ρ : Labels γ (Fin m))

theorem fine_shelf (h : Large s n) (hZ : Z ⊆ Z') (hz : (Z'.card:ℝ) ≤ s.p 2240000)
    (w : E.SlotIndex) (he : W.current.G.outside w = Y.current.G.outside w)
    (hd : D.sheets.depth w = D'.sheets.depth w)
    (hr : W.current.G.factor w ≤ s.p (-11000000)) :
    ((shelf J' D' ρ w \ shelf J D ρ w).card : ℝ) ≤ s.p 24277600 := by
  have hn : (Fintype.card (FieldIndex n (Fintype.card (Index m))) : ℝ) ≤
      (overhead n : ℝ)^4 := by exact_mod_cast (h.field_count E.card)
  refine (Parity.Plan.union_diff _ _ (fine_sheet J J' D D' ρ h hZ hz w he hd hr)).trans
    ((mul_le_mul_of_nonneg_right hn (mul_nonneg (by positivity) (s.nn _))).trans ?_)
  rw [← mul_assoc,← pow_add]
  exact (mul_le_mul_of_nonneg_right (h.cost _ (by decide)) (s.nn _)).trans
    ((s.mul _ _).trans_le (s.mono (by decide)))

end SFM.LiveProgress.Reset.Projection

namespace SFM.Prior.Control.MemoryAt.View
open Finset RestrictionAudit InformationCost LiveProgress
open EpochCounts (Grid)
open scoped Classical

variable {n : ℕ} {ι : Type} [Fintype ι] {s : Budget.Scale} {G : Grid s n}
    {g : Ground n} {X : ι → SetAt n} {b : ℕ}
    {A W A' W' : MemoryAt s G ι g} (P : View X b A W) (Q : View X b A' W')
    (h : Large s n)

theorem slot_repair (hb : A.base.μ = A'.base.μ)
    (hz : (A.next X b P.ready).old ⊆ (A'.next X b Q.ready).old)
    (w : Position G g) (he : A.piece X b w = A'.piece X b w) :
    ((Q.slot h w \ P.slot h w).card : ℝ) ≤ s.p 24277600 := by
  rcases le_total (s.p (-11000000)) (G.radius w.1) with hc|hc
  · exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (Q.slot_coarse h w hc)
  have hr : P.slot h w = Reset.Projection.shelf (P.project Q hb) (P.resident Q hb h) g.labels w := by
    rcases A with ⟨⟨μ,_,_,_⟩,_,_,_⟩
    rcases A' with ⟨⟨μ',_,_,_⟩,_,_,_⟩
    change μ = μ' at hb
    subst μ'
    rfl
  rw [hr]
  exact Reset.Projection.fine_shelf (P.project Q hb) Q.projection (P.resident Q hb h)
    (Q.design h) g.labels h hz Q.count w (P.outside Q hb he)
    (congrFun (P.depth_eq Q hb h) w) hc

end SFM.Prior.Control.MemoryAt.View
end
