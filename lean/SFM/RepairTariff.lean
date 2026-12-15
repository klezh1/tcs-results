module

public import SFM.PriorPriceMotion
public import SFM.RepairVisitCost
public import SFM.RepairCredit

/-!
# Costs of the first and current watches of an epoch

The persistent bank uses the positions and primary threshold counts
at the original watch. Each later sample charges only the labels
exposed in the current watch and the two boundary bins per level.
-/

@[expose] public section
namespace SFM.Prior.Control.MemoryAt.View

open Finset Budget Movement RestrictionAudit Repair Repair.Limits InformationCost
open EpochCounts (Grid)
open CenterUpdate.Host.Epoch (mesh Projection)
open scoped Classical
noncomputable section

variable {n b : ℕ} {ι : Type} [Fintype ι] {s : Scale} {G : Grid s n}
    {g : Ground n} {X : ι → SetAt n} {A W Y Z : MemoryAt s G ι g}
    (P : View X b A W) (D : View X b Y Z) (h : Large s n)

local notation "V" => P.tariff D h

theorem tariff_small : (V).Small (n^40) :=
  P.projection.price_small (P.design h) g.labels (D.board h) _ _ h g.size_le le_rfl

theorem tariff_length {F : Finset (SetAt n)} (hF : F.card ≤ n^40)
    (l : MeasuredSample.History (Fin n)) (a : Option ((D.board h).Bank (mesh s))) :
    (V).charge l F a + (V).lengthBits a + 2 ≤ n^50 :=
  P.projection.price_length (P.design h) g.labels (D.board h) _ _ h g.size_le le_rfl hF l a

theorem tariff_phase : ((V).calls : ℝ) ≤ 1/8 * s.p 1 * s.p 24277718 := by
  have hq : (V).queries ≤ (P.screen.touch.card * (jumpCap s + 1)+1) * overhead n ^ 256 :=
    P.projection.price_phase (P.design h) g.labels (D.board h) _ _ h g.size_le
  have hr : (V).r + 1 ≤ overhead n :=
    P.projection.price_rounds (P.design h) g.labels (D.board h) _ _
  exact (Nat.cast_le.mpr (Nat.mul_le_mul_left ((V).r+1) hq)).trans
    (credit_phase h (P.screen.touch_bound P.count) le_rfl hr)

include h in
theorem tariff_exceptions :
    (Projection.cap P.screen : ℝ) ≤ (overhead n:ℝ)^2 * s.p 31999936 := by
  change ((max P.screen.moved.card (Projection.exceptionCap s g.size) : ℕ):ℝ) ≤ _
  rw [Nat.cast_max]
  refine max_le ?_ (transitions h g.size_le)
  exact (P.screen.moved_bound P.count).trans
    ((s.mono (show (2944000:ℤ) ≤ 31999936 by decide)).trans
      (le_mul_of_one_le_left (s.nn _) (one_le_pow₀ (overhead_real n))))

theorem tariff_install :
    (((V).base.card + (V).bankCalls : ℕ):ℝ) ≤ 1/8 * s.p 1 * s.p 31999936 := by
  have ha : Fintype.card (Fin g.size) ≤ n+1 :=
    (Fintype.card_fin _).le.trans (g.size_le.trans (Nat.le_succ _))
  have hd := Limits.dyadic_depth h (D.design h).tick (N := mesh s) (by omega)
  obtain ⟨hl,hr,hk⟩ := Limits.parameters n
  have hz := Projection.field_count h g.size_le
  have hp := D.projection.peaks (D.design h) g.labels D.high
  have hb := peaks_book h ha hz (setup hz hl hr hk) hd hp
  exact (Nat.cast_le.mpr hb).trans
    (credit_sites h (D.screen.sites_bound D.count) (D.tariff_exceptions h))

theorem tariff_fresh (F : Finset (SetAt n)) (l : MeasuredSample.History (Fin n)) :
    ((V).charge l F none : ℝ) ≤ F.card + 1/8 * s.p 1 * s.p 31999936 +
      1/8 * s.p 1 * s.p 24277718 := by
  have h₁ : (V).charge l F none ≤ F.card + ((V).base.card + (V).bankCalls) + (V).calls := by
    have hh := (fresh_card l ((V).base ∪ F)).trans (card_union_le _ _)
    change (fresh l ((V).base ∪ F)).length + (V).bankCalls + (V).calls ≤ _
    omega
  refine (Nat.cast_le.mpr h₁).trans ?_
  rw [Nat.cast_add,Nat.cast_add _ ((V).base.card + _)]
  exact add_le_add (add_le_add_right (P.tariff_install D h) _) (P.tariff_phase D h)

theorem tariff_stored {a : (D.board h).Bank (mesh s)}
    {l : MeasuredSample.History (Fin n)} (hs : (V).Stored l a) (F : Finset (SetAt n)) :
    ((V).charge l F (some a) : ℝ) ≤ F.card + 1/8 * s.p 1 * s.p 24277718 := by
  have h₁ : (fresh l (V).base).length = 0 := by
    rw [fresh_length,sdiff_eq_empty_iff_subset.mpr hs.physical,card_empty]
  have h₂ := fresh_union l (V).base F
  rw [h₁,zero_add] at h₂
  change (((fresh l ((V).base ∪ F)).length + 0 + (V).calls : ℕ):ℝ) ≤ _
  rw [add_zero,Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr (h₂.trans (fresh_card l F))) (P.tariff_phase D h)

end
end SFM.Prior.Control.MemoryAt.View
