module

public import SFM.SlabLocalAtomVisit
public import SFM.CompetitorLift
public import SFM.CenterUpdateLayout

/-!
# Agreement of the price sampler and the retained subgradient

The controller resolves rounded-position ties using the same public
delegates as the price sampler. Taking sums of the atomwise lifts
therefore gives the exact reference vector used for calibration.
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection
open Finset Slab SlabSlack Kernels FiniteMenu RestrictionAudit LiveProgress LiveProgress.Reset
open CountSort Competitor Repair Repair.Dyadic
open scoped Classical
noncomputable section

theorem key_order {ι : Type} (l : List ι) (p : ι ↪ ℕ) (u : ι → ℕ) {δ : ℝ} (hd : 0 < δ)
    (hn : l.Nodup)
    (hs : l.Pairwise fun i j =>
      toLex (OrderDual.toDual ((u i : ℝ) * δ), p i) ≤
        toLex (OrderDual.toDual ((u j : ℝ) * δ), p j)) :
    l.Pairwise (fun i j => sorted p u i < sorted p u j) := by
  have hnd : l.Pairwise (fun i j => i ≠ j) := hn
  refine (List.pairwise_and_iff.mpr ⟨hs,hnd⟩).imp ?_
  intro i j h
  rw [sorted_lt]
  obtain h₁ | ⟨h₁,h₂⟩ := Prod.Lex.toLex_le_toLex.mp h.1
  · left
    have hlt : (u j : ℝ) * δ < (u i : ℝ) * δ := h₁
    exact Nat.cast_lt.mp ((mul_lt_mul_iff_left₀ hd).mp hlt)
  · right
    have he : (u i : ℝ) * δ = (u j : ℝ) * δ := h₁
    exact ⟨Nat.cast_injective (mul_right_cancel₀ hd.ne' he),
      lt_of_le_of_ne h₂ (fun hp => h.2 (p.injective hp))⟩

variable {L Ω β : Type} [Fintype L] [Fintype Ω] [LinearOrder β] {s : Budget.Scale}
    {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω} {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m} (J : Projection W g)
    {k : E.SlotIndex} (D : Design W.current k n (mesh s)) (ρ : Labels (Fin n) (Fin m))
    {ν : Law Ω} {f : Ω → Finset (Fin n) → ℝ} {K : Finset (Form (Finset (Fin n)))}
    {l : List (Finset (Fin n))}
    (H : Site ν f K l (compose ρ g.labels) J.active.layout)
    (r : Fin g.size ↪ β)

theorem model_order :
    J.active.layout.order.Pairwise fun i j =>
      sorted (J.model D ρ).rank (J.model D ρ).now i <
        sorted (J.model D ρ).rank (J.model D ρ).now j := by
  refine key_order _ _ _ (unit_pos (mesh s)) J.active.order_nodup ?_
  have hh : J.active.order.Pairwise fun i j =>
      toLex (OrderDual.toDual (J.active.angular i), (J.model D ρ).rank i) ≤
        toLex (OrderDual.toDual (J.active.angular j), (J.model D ρ).rank j) :=
    J.active.key_sorted
  rw [J.angular] at hh
  exact hh

theorem model_reference (o : Ω) (ho : o ∈ ν.support) :
    (J.model D ρ).reference (f o) = (H.visit r o).g := by
  rw [PriceTransport.Model.reference,J.model_table_visit D ρ H r o ho]
  exact (ordered_totals J.active.layout.A r _
    (partition_of_perm J.active.layout (List.Perm.refl _)) (H.visit r o).submodular
    (H.visit r o).lift (J.model_order D ρ)).symm

end
end SFM.CenterUpdate.Host.Epoch.Projection
