module

public import SFM.FiniteMenuFoldCharge

/-!
# The complete deterministic primary stock

The entire stock is charged at initial acquisition. Later on, the
underlying trial histories need only retain those same physical
addresses. The public ledger identifies the stored field parameters.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Projection
open Finset CenterUpdate RestrictionAudit CenterUpdate.Host.Epoch BaseField Repair.Dyadic
open InformationCost
open scoped Classical
noncomputable section

variable {L Ω γ : Type} [Fintype L] [Fintype Ω] [Fintype γ] [DecidableEq γ]
    {s : Budget.Scale} {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω}
    {R T R' T' : E.Row} {Z Z' : Finset (Index m)}
    {W : E.Watch R T Z} {Y : E.Watch R' T' Z'} {g g' : Ground m}
    (J : Projection W g) (J' : Projection Y g')
    {k k' : E.SlotIndex} (D : Design W.current k n (mesh s))
    (D' : Design Y.current k' n (mesh s))
    (ρ : Labels γ (Fin m)) {l : List (Finset γ)}

def primaryBank := univ.biUnion (profile J D ρ)

theorem covers (hp : primaryBank J D ρ ⊆ l.toFinset) (dir : FoldIndex m s) :
    Repair.primary J.active.layout.q
      (Windows.pull D.bank (plateau (mesh s)) (lift J.active) dir)
      (RelativeGain.Masks.project (compose ρ g.labels) J.active.layout.A) ⊆ l.toFinset :=
  (subset_biUnion_of_mem (profile J D ρ) (mem_univ dir)).trans hp

theorem start (h : Large s n) (hZ : (Z.card:ℝ) ≤ s.p 2240000) :
    64*((Repair.fresh l (primaryBank J D ρ)).length:ℝ) ≤ s.p 31999937 := by
  have h₀ := Repair.fresh_biUnion l univ (profile J D ρ)
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr h₀
  rw [Nat.cast_sum] at h₁
  have h₂ : ((Repair.fresh l (primaryBank J D ρ)).length:ℝ) ≤
      ∑ _ : FoldIndex m s, (overhead n:ℝ)^2 * s.p 31999936 := by
    refine h₁.trans (sum_le_sum fun i _ => ?_)
    exact (Nat.cast_le.mpr (Repair.fresh_card _ _)).trans
      (setup_cost h E.card (W.sites hZ) (initial J D ρ i))
  rw [sum_const,card_univ,nsmul_eq_mul] at h₂
  have hc : (Fintype.card (FoldIndex m s):ℝ) ≤ (overhead n:ℝ)^7 :=
    by exact_mod_cast directions h E.card
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (by positivity) (s.nn _)))
  have h₄ : (64:ℝ) ≤ overhead n := by
    exact_mod_cast (by decide : 64 ≤ 2^20).trans (overhead_min n)
  refine (mul_le_mul h₄ h₃ (by positivity) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc _ _ (s.p _),← pow_add,← mul_assoc,← pow_succ']
  exact (mul_le_mul_of_nonneg_right (h.cost _ (by decide)) (s.nn _)).trans_eq (s.mul _ _)

def Common (D : Design W.current k n (mesh s)) (D' : Design Y.current k' n (mesh s)) :=
  s.p 2240064 ≤ (Fintype.card (Index m):ℝ) →
    ∃ v, Uses D v ∧ Uses D' v

theorem replace {K : Type} (x : Repair.Layout (Fin m) K) (hx : x.pos = Y.position)
    (hc : Repair.cuts (expand ρ ∅) (Projection.blocks ρ) (size (mesh s)) x ⊆ l.toFinset)
    (hZ : Z ⊆ Z') (hz : (Z'.card:ℝ) ≤ s.p 2240000)
    (hs : Common D D') (hd : HighFlat D') (hp : primaryBank J D ρ ⊆ l.toFinset)
    (dir : FoldIndex m s) :
    ((Repair.fresh l (profile J' D' ρ dir)).length:ℝ) ≤ s.p 18369000 := by
  by_cases ht : s.p 2240064 ≤ (Fintype.card (Index m):ℝ)
  · obtain ⟨v,h,h'⟩ := hs ht
    rcases lt_or_ge (4*s.p (-15872000)) (span (unit (mesh s)) dir.1.val) with hh | hh
    · have hu := (flat J' D' ρ dir x hx hd hh).trans hc
      rw [Repair.fresh_length,sdiff_eq_empty_iff_subset.mpr hu,card_empty,Nat.cast_zero]
      exact s.nn _
    exact (Nat.cast_le.mpr (restore J J' D D' ρ dir h h' hZ (covers J D ρ hp dir))).trans
      (restoration_cost hz ((tick_span dir).trans hh))
  · have hl : (m:ℝ) ≤ s.p 2240064 := by
      have hc : m ≤ Fintype.card (Index m) := by
        simp [Index]
      exact (Nat.cast_le.mpr hc).trans (le_of_not_ge ht)
    refine (Nat.cast_le.mpr (tiny J' D' ρ dir)).trans ?_
    push_cast
    linarith only [hl,Repair.step_of_small s 2240064 (by decide),
      s.step_le (show (2240064:ℤ) < 18369000 by decide)]

theorem renew {K : Type} (x : Repair.Layout (Fin m) K) (hx : x.pos = Y.position)
    (hc : Repair.cuts (expand ρ ∅) (Projection.blocks ρ) (size (mesh s)) x ⊆ l.toFinset)
    (h : Large s n) (hZ : Z ⊆ Z') (hz : (Z'.card:ℝ) ≤ s.p 2240000)
    (hs : Common D D') (hd : HighFlat D') (hp : primaryBank J D ρ ⊆ l.toFinset) :
    ((Repair.fresh l (primaryBank J' D' ρ)).length:ℝ) ≤ s.p 18369001 := by
  have h₀ := Nat.cast_le (α := ℝ) |>.mpr (Repair.fresh_biUnion l univ (profile J' D' ρ))
  rw [Nat.cast_sum] at h₀
  have he := h₀.trans (sum_le_sum (fun i _ => replace J J' D D' ρ x hx hc hZ hz hs hd hp i))
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  have hb : (Fintype.card (FoldIndex m s):ℝ) ≤ (overhead n:ℝ)^7 :=
    by exact_mod_cast directions h E.card
  exact he.trans ((mul_le_mul_of_nonneg_right (hb.trans (h.cost _ (by decide))) (s.nn _)).trans_eq
    (s.mul _ _))

end
end SFM.LiveProgress.Reset.Projection
