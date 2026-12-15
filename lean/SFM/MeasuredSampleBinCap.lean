module

public import SFM.MeasuredSampleBinBias

/-!
# Charge for the assembled bin draw

An active fiber belongs to one count group. Its signed sum is therefore
paid once. All extra terms are charged to the mask residual energy.
The factor below is polynomial in the logarithmic depths, calibration
parameters and the number of occupied counts.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh.Bin

open Finset SignBase CountSort PriceTransport Travel
open scoped Classical
noncomputable section

variable {α ι β δ κ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    [LinearOrder β] [LinearOrder δ] {p : Bin α ι β δ}
    {f : Table α} {L J : ℕ} {a : Records ι}

def inflation (L J : ℕ) : ℝ :=
  512 * (L : ℝ) * (J : ℝ)^2 * (100 * Bucket.blockFactor L)

def factor (L J : ℕ) (D W K : ℝ) :=
  inflation L J * (2 + K * (4 * (4 * W))) + 2 * (K * (2 * D * (4 * W))) + 2

theorem inflation_nonneg (L J : ℕ) : 0 ≤ inflation L J :=
  mul_nonneg (by positivity) (mul_nonneg (by norm_num) (Bucket.blockFactor_nonneg _))

theorem factor_nonneg (L J : ℕ) {D W K : ℝ} (hd : 0 ≤ D) (hw : 0 ≤ W) (hk : 0 ≤ K) :
    0 ≤ factor L J D W K := by
  have := inflation_nonneg L J
  unfold factor
  positivity

theorem factor_mono (L J : ℕ) {D W K d w k : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w) (hk : 0 ≤ k)
    (hd' : d ≤ D) (hw' : w ≤ W) (hk' : k ≤ K) :
    factor L J d w k ≤ factor L J D W K := by
  have := inflation_nonneg L J
  unfold factor
  gcongr <;> linarith

private theorem costs {A D W K G E : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hw : 0 ≤ W) (hk : 0 ≤ K) (hg : 0 ≤ G) :
    A * (G + 2*E + K * (4 * (4 * E * W))) + 2 * (K * (2 * D * (4 * E * W))) + 2*E ≤
      (A * (2 + K * (4 * (4 * W))) + 2 * (K * (2 * D * (4 * W))) + 2) * (G + E) := by
  have ht : 0 ≤ (A * (1 + K * (4 * (4 * W))) + 2 * (K * (2 * D * (4 * W))) + 2) * G :=
    by positivity
  linarith only [ht]

omit [LinearOrder β] in
theorem Correct.first_sum (ha : p.Correct f a L) (J : ℕ) :
    ∑ d ∈ occupied p.key, p.first d (a d) L J f ≤
      inflation L J * ∑ d ∈ occupied p.key, p.benchmark d f := by
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hm := mul_le_mul_of_nonneg_left (ha d hd).2
    (show 0 ≤ 512 * (L : ℝ) * (J : ℝ)^2 by positivity)
  refine le_trans hm ?_
  unfold inflation Bucket.limit
  exact le_of_eq (by ring)

variable [Fintype κ] (M : κ → Finset ι)

theorem Correct.total_bound (ha : p.Correct f a L) (J : ℕ) (hf : IsSubmodular f)
    (hkey : p.key = count M) (hr : Respects M p.rep) (hk : Concentrated p.key p.rep) :
    p.total a L J f ≤
      factor L J (depth ι) (logFactor ι) (occupied p.key).card *
        (mass p.rep (p.priceVector f) + energy M (p.table f) (p.priceVector f)) := by
  let G := mass p.rep (p.priceVector f)
  let E := energy M (p.table f) (p.priceVector f)
  let K : ℝ := (occupied p.key).card
  let W := logFactor ι
  let D : ℝ := depth ι
  have hs := p.sub f hf
  have he := p.zero f
  have h₁ : ∑ d ∈ occupied p.key, p.benchmark d f ≤
      G + 2*E + K * (4 * (4 * E * W)) := by
    unfold benchmark pool part
    dsimp only [K]
    rw [hkey] at hk ⊢
    exact benchmark_sum p.rep p.source M p.target hr hk hs he
  have h₂ : ∑ d ∈ occupied p.key, p.second d f ≤ 2 * (K * (2 * D * (4 * E * W))) := by
    unfold second part
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    dsimp only [K]
    rw [hkey]
    exact sector_charge p.rep p.source M hr hs he
  have h₃ : p.strictWeight f ≤ 2 * E := by
    unfold strictWeight
    rw [hkey]
    exact CountMotion.cap_le _ _ M hs he
  have h₄ := (ha.first_sum J).trans (mul_le_mul_of_nonneg_left h₁ (inflation_nonneg L J))
  unfold total rowsWeight Marks.total weight
  rw [sum_add_distrib]
  refine (add_le_add (add_le_add h₄ h₂) h₃).trans ?_
  exact costs (inflation_nonneg L J) (Nat.cast_nonneg _) (by unfold W logFactor; positivity)
    (Nat.cast_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

theorem occupied_le : (occupied (count M)).card ≤ Fintype.card κ + 1 := by
  have hs : occupied (count M) ⊆ range (Fintype.card κ + 1) := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  simpa using card_le_card hs

end
end SFM.MeasuredSample.Mesh.Bin
