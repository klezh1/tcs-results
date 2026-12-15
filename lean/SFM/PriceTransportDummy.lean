module

public import SFM.CenterUpdateCost

/-!
# The two possible constant bits at a dummy endpoint

Choosing the nearer fixed bit bounds the current retained disagreement
by a constant times the radius of the rounded atom. The choice is
made once for both directions of an edge.
-/

@[expose] public section
namespace SFM.CenterUpdate.Current.Active
open Finset Budget
open scoped Classical
noncomputable section

variable {V Ω σ κ α : Type*} [Fintype V] [Fintype Ω] [Fintype κ]
    {s : Scale} {H : Current s V Ω σ κ} [Fintype α] [DecidableEq α]
    (P : H.Active α)

theorem dummy_charge (i : P.Index) :
    ∃ b : Bool, H.now.raw (P.mark i) (if b then H.hi else H.lo) ≤
      s.p 800001 * radius (P.angular i) := by
  have hc := H.edge_near (P.representative i)
  have hu := (H.angle_radius (P.representative i)).1
  have hr : 128 ≤ s.p 800001 := by
    have h₁ := s.step_le (show (0:ℤ) < 1 by decide)
    rw [s.pzero] at h₁
    linarith only [h₁,s.step_le (show (1:ℤ) < 800001 by decide)]
  have he : min (H.now.q (P.mark i)) (1 - H.now.q (P.mark i)) ≤
      s.p 800001 * radius (P.angular i) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (P.radius_nonneg i))
    unfold radius at hu ⊢
    change _ ≤ 128 * (min (H.q (P.mark i)) (1 - H.q (P.mark i)) / 16)
    linarith only [hc,hu]
  obtain ⟨hl,hh⟩ := H.bits.retained_edges (P.mark i)
  rcases le_total (H.now.q (P.mark i)) (1 - H.now.q (P.mark i)) with h | h
  · exact ⟨false, hl.trans_le ((min_eq_left h).symm.trans_le he)⟩
  · exact ⟨true, hh.trans_le ((min_eq_right h).symm.trans_le he)⟩

theorem dummy_both (i : P.Index) :
    ∃ b : Bool, let v := if b then H.hi else H.lo
    H.now.raw (P.mark i) v ≤ s.p 800001 * radius (P.angular i) ∧
    H.now.raw v (P.mark i) ≤ s.p 800001 * radius (P.angular i) := by
  obtain ⟨b,h⟩ := P.dummy_charge i
  exact ⟨b,h,(H.now.raw_pseudo.symm _ _).trans_le h⟩

end
end SFM.CenterUpdate.Current.Active
