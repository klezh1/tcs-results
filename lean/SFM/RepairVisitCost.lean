module

public import SFM.RepairVisitSmall
public import SFM.MeasuredSampleVisitSite

/-!
# Public size of the actual price visit
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection

open Finset Budget RestrictionAudit Repair Repair.Dyadic Repair.Phases
open PriceTransport LiveProgress LiveProgress.Reset MeasuredSample InformationCost
open PriceTransport.Model.Visit
open scoped Classical
noncomputable section

variable {L Ω κ : Type} [Fintype L] [Fintype Ω] [Fintype κ] [DecidableEq κ]
    {s : Budget.Scale} {n m : ℕ} {E : Host.Epoch s n (Index m) L Ω}
    {R T : E.Row} {Z : Finset (Index m)}
    {W : E.Watch R T Z} {g : Ground m} (J : Projection W g)
    {k : E.SlotIndex} (D : Design W.current k n (mesh s)) (ρ : Labels (Fin n) (Fin m))
    (B : PriceTransport.Model (Fin m) (Fin n) ℕ κ (Field m (mesh s)))
    (U : Finset (Fin m)) (j : ℕ)

local notation "V" => J.priceVisit D ρ B U j

theorem field_count (h : Large s n) (hm : m ≤ n) :
    Fintype.card (Field m (mesh s)) ≤ (overhead n)^32 :=
  model_count h (by
    simp only [Index,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    omega)

theorem price_small (h : Large s n) (hm : m ≤ n) (hj : j ≤ jumpCap s) :
    (V).Small (n^40) :=
  standard_small B (J.model D ρ) U j (mesh s) _ _ _ (J.model_geometry D ρ)
    h hm (field_count h hm) D.tick hj

theorem price_length (h : Large s n) (hm : m ≤ n) (hj : j ≤ jumpCap s)
    {F : Finset (Finset (Fin n))} (hF : F.card ≤ n^40)
    (l : History (Fin n)) (a : Option (B.Bank (mesh s))) :
    (V).charge l F a + (V).lengthBits a + 2 ≤ n^50 :=
  standard_length B (J.model D ρ) U j (mesh s) _ _ _ (J.model_geometry D ρ)
    h hm (field_count h hm) D.tick hj hF l a

theorem price_phase (h : Large s n) (hm : m ≤ n) :
    (V).queries ≤ (U.card * (j+1)+1) * (overhead n)^256 := by
  have ha : Fintype.card (Fin m) ≤ n+1 := by rw [Fintype.card_fin]; omega
  have hn := Limits.dyadic_depth h D.tick (N := mesh s) (by omega)
  obtain ⟨hl,hr,hk⟩ := Limits.parameters n
  exact (Limits.paid_phase h ha (field_count h hm) hl hr hk hn (overhead_one n)
    U.card j (2*n)).1

theorem price_rounds : (V).r + 1 ≤ overhead n := by
  change 305 * Sparse.levels (2*n) + 1 ≤ 2^20 * Sparse.levels (2*n)
  have := Sparse.levels_pos (2*n)
  omega

end
end SFM.CenterUpdate.Host.Epoch.Projection
