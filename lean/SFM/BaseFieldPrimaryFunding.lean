module

public import SFM.BaseFieldPrimaryPrice
public import SFM.InternalPricePrimaryRecord
public import SFM.SparseDesignBudget
import Mathlib.Tactic.Positivity

/-!
# Paying all cuts of a primary family

A successful row contributes at most eight times its local augmented
width times the common comparison rate. The windows have disjoint
enlargements, so this estimate sums over an entire parity family.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design
open Finset CenterUpdate BaseField BaseField.Windows FilterMesh FilterPilot InformationCost
open scoped Classical
noncomputable section

variable {V Ω σ κ α β W : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] [Fintype W]
  (R : Design H k n d) (P : H.Active α)
  [LinearOrder β] {r : α ↪ β} (U : Frame P.layout r (scale P k) Ω)
  (Y : R.Plans P) (Q : Strips.Decisions U Y)
  (O : P.OnRows U)
  (hf : Embedding.factor P.Index (Coordinates V κ n d) (Distortion V d) ≤ s.p 1 / 32)
  (hm : ∀ o ∈ U.ν.support, U.B o = R.total P U Y Q o)
  (he : Fintype.card (Entries V κ n) ≤ overhead n ^ 16)
  (v : Direction (Fintype.card V) d) (index : W → ℤ) (hp : Parity index)

include O hf hm he hp

theorem primary_sum_rate (o : Ω) (ho : o ∈ U.ν.support) :
    (∑ w, (8 * sparseRate n) * R.primaryBudget P v (index w) (U.V o).f) ≤
      (overhead n : ℝ)^256 * U.B o := by
  have hn := sparseRate_nn n
  have hb := U.nonneg o ho
  have hu := (R.primary_sum P v U hp o).trans ((R.common_integral P U Y Q O hf hm o ho).trans
    (mul_le_mul_of_nonneg_left ((R.profile P U Y Q hm).lower ho) zero_le_two))
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) hn)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  have hc : 0 ≤ 4 + 2 * (Fintype.card (Entries V κ n) : ℝ) := by positivity
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (sparse_budget_factor he)) hb
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hn]) hc

variable (idx : W → CellIndex v)
  (Z : ∀ a, R.offerAt P U (⟨v,idx a⟩))
  (x : ∀ a, Region (width v) (idx a) P.layout.q)
  (hA : 0 < A) (phase : W → Fin (phases d))
  (T : ∀ a, (R.scenes P U (fun u => ⟨v,idx u⟩) Z x hA phase a).Design
    (block P.layout (width v) (idx a)))
  (ht : ∀ a, (T a).Built (R.scenes P U (fun u => ⟨v,idx u⟩) Z x hA phase a).mainWitness
    (prior P.layout (width v) (idx a)))
  (τ : Instruction α P.Index → ℝ) (hτ : ∀ a, (T a).supports τ)

omit hp in
theorem primary_funded (large : Large s n) (hn : Fintype.card α ≤ n)
    (hu : (A:ℝ) ≤ s.p 65) (hp' : Parity (fun w => (idx w).val))
    (hsel : ∀ w, ∀ o ∈ U.ν.support,
      (1:ℝ)/2^(Z w).depth * ((T w).M (U.V o).f (prior P.layout (width v) (idx w)) τ +
        (T w).L (U.V o).f τ / (A:ℝ)^2) ≤
      8 * sparseRate n * R.primaryBudget P v (idx w) (U.V o).f) :
    (R.primary_booking P U (fun u => ⟨v,idx u⟩) Z x hA phase T ht τ hτ).Funding
      ((overhead n:ℝ)^256) := by
  have ht' : (A:ℝ)^2 ≤ s.p 199 := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hu _).trans ?_
    rw [sq,s.mul]
    exact s.mono (by decide)
  apply Booking.funding _ (fun _ => (A:ℝ)^2) (fun _ => ⟨pow_pos (Nat.cast_pos.mpr hA) _,ht'⟩)
    (fun a => R.primary_segment P v (x a) hA ((Z a).y,phase a) hn)
    (fun a => R.primary_ordered P v (x a) hA ((Z a).y,phase a)) (large.cost _ (by decide))
  intro o ho
  exact (sum_le_sum fun w _ => hsel w o ho).trans
    (R.primary_sum_rate P U Y Q O hf hm he v (fun w => (idx w).val) hp' o ho)

end
end SFM.LiveProgress.Reset.Design
