module

public import SFM.MeasuredSampleVisitSite
public import SFM.PriceTransportCertificate
public import SFM.LiveProgressRemap

/-!
# Bounds at a stored absolute-price stamp
-/

@[expose] public section
namespace SFM.CenterUpdate.Host.Epoch.Projection

open Finset Budget RestrictionAudit Repair Repair.Dyadic Repair.Phases
open PriceTransport LiveProgress LiveProgress.Reset MeasuredSample InformationCost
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

def price_factor (n : ℕ) : ℕ := (overhead n)^256

theorem price_factor_pos (n : ℕ) : 0 < price_factor n :=
  pow_pos (overhead_one n) _

theorem price_extent (h : Large s n) (hm : Fintype.card (Index m) ≤ n+2) :
    2 * (2 * Boost.distortion (Fintype.card (Index m))) + 2 ≤ (price_factor n : ℝ) := by
  have hb : (2:ℝ)^20 ≤ (overhead n:ℝ) := by exact_mod_cast overhead_min n
  unfold price_factor Boost.distortion
  rw [Nat.cast_pow]
  apply le_trans _ (le_self_pow₀ (overhead_real n) (show 256 ≠ (0 : ℕ) by decide))
  linarith only [h.grid_cost hm,hb]

theorem price_lip (s : Scale) (n : ℕ) :
    2 * s.p 64 + 1 + 16 ≤ Threshold.allowance n * s.p 64 := by
  have hb : (2:ℝ)^20 ≤ (overhead n:ℝ) := by exact_mod_cast overhead_min n
  have hm : 19 ≤ Threshold.allowance n :=
    (show 19 ≤ (overhead n:ℝ) by linarith only [hb]).trans
      (le_self_pow₀ (overhead_real n) (show 256 ≠ (0 : ℕ) by decide))
  have hh : 1 ≤ s.p 64 := by rw [← s.pzero]; exact s.mono (by decide)
  linarith only [mul_le_mul_of_nonneg_right hm (s.nn 64),hh]

theorem price_pays (h : Large s n) (hm : Fintype.card (Index m) ≤ n+2)
    {l : History (Fin n)} {a : B.Bank (mesh s)} {z : Setup.Stamp (Fin n)}
    {f : Table (Fin n)} (hv : (V).Valid) (hr : (V).Ready l a z)
    (hf : IsSubmodular f) (hg : (V).Good f a z) :
    Transport.W (Travel.cost (boosted J.active k (s.p (-14912000))) (J.model D ρ).radii)
      (Slab.balanced ((J.model D ρ).reference f)) ≤ z.cost f := by
  have he := Threshold.bias h D.tick (price_factor_pos n)
  exact hr.accepts.pays hv.rate (J.model_geometry D ρ) (price_extent h hm) hf
    (J.model_fine D ρ) he (s.nn _) hg.bank hg.success
    (by linarith only [s.small (show (-640000000 : ℤ) < 0 by decide)])

end
end SFM.CenterUpdate.Host.Epoch.Projection
