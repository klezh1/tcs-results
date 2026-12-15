module

public import SFM.BaseFieldTrial
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# A good pre-calibration trial and the least observed score

At a fixed oracle, first analyze a draw and its unobserved energy, then
amplify that event by the independent product law. The deterministic
transfer to measured score bounds uses calibration only after a good
trial has been located in the proof. The algorithm itself sees only
acceptance and order comparisons between the scores.
-/

@[expose] public section
namespace SFM.BaseField
open Finset SlabSlack
open scoped Classical
noncomputable section

variable {X : Type*}

namespace Profile
variable (P : Profile X) {d : ℕ} {V : X → ℝ} {B : ℝ}

/-- A sufficient event defined before any calibration data are generated. -/
def good (d : ℕ) (V : X → ℝ) (B : ℝ) (x : X) :=
  P.accept x ∧ P.p d x * V x ≤ 2 * B

def bad (d : ℕ) (V : X → ℝ) (B : ℝ) (x : X) : ℝ :=
  if P.good d V B x then 0 else 1

/-- Importance sampling cancels the unobserved profile mass pointwise. -/
theorem correction (hd : P.Covers d) {x : X} (hx : x ∈ P.μ.support)
    (ha : P.accept x) :
    2 * P.draw.prob x * P.p d x ≤ P.μ.prob x := by
  have hr : P.p d x * P.twice x ≤ P.b :=
    (activation_bounds P.positive.le ha (hd x hx)).2
  apply le_of_mul_le_mul_right _ P.positive
  rw [mul_right_comm, P.draw_mass, mul_assoc, mul_comm (P.twice x)]
  exact mul_le_mul_of_nonneg_left hr (P.μ.nonneg x hx)

theorem reject_charge {x : X} (hx : x ∈ P.μ.support) (ha : ¬P.accept x) :
    2 * P.draw.prob x ≤ P.μ.prob x := by
  apply le_of_mul_le_mul_right _ P.positive
  rw [P.draw_mass]
  exact mul_le_mul_of_nonneg_left (le_of_not_ge ha) (P.μ.nonneg x hx)

private theorem charge_bad (hd : P.Covers d) (hB : 0 < B)
    (hv : ∀ x ∈ P.μ.support, 0 ≤ V x) (x : X) (hx : x ∈ P.μ.support) :
    P.draw.prob x * P.bad d V B x * (4 * B) ≤
      P.μ.prob x * (2 * B + V x) := by
  have hu := P.μ.nonneg x hx
  have ht := P.draw.nonneg x hx
  have hxv := hv x hx
  by_cases hg : P.good d V B x
  · rw [bad, ite_eq_left hg, mul_zero, zero_mul]
    positivity
  rw [bad, ite_eq_right hg, mul_one, mul_add]
  by_cases ha : P.accept x
  · have he : 2 * B < P.p d x * V x := lt_of_not_ge fun he => hg ⟨ha, he⟩
    have hc := mul_le_mul_of_nonneg_right (P.correction hd hx ha) hxv
    have hb := mul_le_mul_of_nonneg_left he.le (show 0 ≤ 2 * P.draw.prob x by positivity)
    linarith only [hc, hb, mul_nonneg hu (show 0 ≤ 2 * B by positivity)]
  · have hr := mul_le_mul_of_nonneg_right (P.reject_charge hx ha) hB.le
    linarith only [hr, mul_nonneg hu hxv]

theorem one_trial (hd : P.Covers d) (hB : 0 < B)
    (hv : ∀ x ∈ P.μ.support, 0 ≤ V x) (havg : P.μ.mean V ≤ B) :
    P.draw.mean (P.bad d V B) ≤ 3 / 4 := by
  have h : P.draw.mean (P.bad d V B) * (4 * B) ≤ P.μ.mean (fun x => 2 * B + V x) := by
    rw [Law.mean, sum_mul, Law.mean]
    exact sum_le_sum fun x hx => P.charge_bad hd hB hv x hx
  rw [Law.mean_add, Law.mean_const] at h
  apply le_of_mul_le_mul_right _ (show 0 < 4 * B by positivity)
  linarith only [h, havg]

end Profile

/-- Independent finite product with its actual probability on every word. -/
def trials (μ : Law X) (r : ℕ) : Law (Fin r → X) where
  support := Fintype.piFinset (fun _ => μ.support)
  prob t := ∏ i, μ.prob (t i)
  nonneg t ht := prod_nonneg fun i _ => μ.nonneg _ (Fintype.mem_piFinset.mp ht i)
  mass := by
    rw [sum_prod_piFinset μ.support (fun _ : Fin r => μ.prob)]
    simp only [μ.mass, prod_const_one]

theorem trials_product (μ : Law X) (r : ℕ) (g : X → ℝ) :
    (trials μ r).mean (fun t => ∏ i, g (t i)) = μ.mean g ^ r := by
  simp only [Law.mean, trials, ← prod_mul_distrib]
  rw [sum_prod_piFinset μ.support (fun (_ : Fin r) x => μ.prob x * g x)]
  simp only [prod_const, card_univ, Fintype.card_fin]

namespace Profile
variable (P : Profile X) {d r : ℕ} {V : X → ℝ} {B : ℝ}

def failed (d : ℕ) (V : X → ℝ) (B : ℝ) (t : Fin r → X) : ℝ :=
  if ∃ i, P.good d V B (t i) then 0 else 1

theorem failure_product (t : Fin r → X) :
    P.failed d V B t = ∏ i, P.bad d V B (t i) := by
  by_cases hg : ∃ i, P.good d V B (t i)
  · rw [failed, ite_eq_left hg]
    obtain ⟨i, hi⟩ := hg
    exact (prod_eq_zero (mem_univ i) (by rw [bad, ite_eq_left hi])).symm
  · have hn (i : Fin r) : ¬P.good d V B (t i) := fun h => hg ⟨i, h⟩
    simp [failed, bad, hn]

/-- Probability of no good trial, without conditioning on the later
pilots succeeding or the continuation of the run. -/
theorem amplified (hd : P.Covers d) (hB : 0 < B)
    (hv : ∀ x ∈ P.μ.support, 0 ≤ V x) (havg : P.μ.mean V ≤ B) (r : ℕ) :
    (trials P.draw r).mean (P.failed d V B) ≤ (3 / 4 : ℝ) ^ r := by
  have he : (P.failed d V B : (Fin r → X) → ℝ) =
      (fun t => ∏ i, P.bad d V B (t i)) := funext P.failure_product
  rw [he, trials_product]
  have hn : 0 ≤ P.draw.mean (P.bad d V B) := by
    refine sum_nonneg fun x hx => mul_nonneg (P.draw.nonneg x hx) ?_
    unfold bad
    split <;> simp
  exact pow_le_pow_left₀ hn (P.one_trial hd hB hv havg) _

end Profile

/-- Accepted indices that beat or tie every accepted index. -/
def winners {r : ℕ} (ok : Fin r → Prop) (score : Fin r → ℝ) : Finset (Fin r) :=
  univ.filter fun i => ok i ∧ ∀ j, ok j → score i ≤ score j

/-- The least index attaining the least accepted score. -/
def select {r : ℕ} (ok : Fin r → Prop) (score : Fin r → ℝ) : Option (Fin r) :=
  if h : (winners ok score).Nonempty then some ((winners ok score).min' h) else none

theorem select_congr {r : ℕ} {ok ok' : Fin r → Prop} {score score' : Fin r → ℝ}
    (ha : ∀ i, ok i ↔ ok' i)
    (hs : ∀ i j, ok i → ok j → (score i ≤ score j ↔ score' i ≤ score' j)) :
    select ok score = select ok' score' := by
  have he : winners ok score = winners ok' score' := by
    ext i
    simp only [winners, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨hi, h⟩ => ⟨(ha i).mp hi, fun j hj =>
        (hs i j hi ((ha j).mpr hj)).mp (h j ((ha j).mpr hj))⟩,
      fun ⟨hi, h⟩ => ⟨(ha i).mpr hi, fun j hj =>
        (hs i j ((ha i).mpr hi) hj).mpr (h j ((ha j).mp hj))⟩⟩
  unfold select
  simp only [he]

theorem selected {r : ℕ} {ok : Fin r → Prop} (score : Fin r → ℝ) (hok : ∃ i, ok i) :
    ∃ i, select ok score = some i ∧ ok i ∧ ∀ j, ok j → score i ≤ score j := by
  have ha : (univ.filter ok).Nonempty := by
    obtain ⟨i, hi⟩ := hok
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hm⟩ := exists_min_image _ score ha
  have hw : (winners ok score).Nonempty :=
    ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2,
      fun j hj => hm j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩⟩
  exact ⟨_, by rw [select, dite_eq_left hw], (mem_filter.mp (min'_mem _ hw)).2⟩

namespace Profile
variable (P : Profile X) {d r : ℕ} {V : X → ℝ} {B : ℝ}

/-- Transfer to the selected score, which can depend on the pilot outcomes.
Only the successful calibration inequality on accepted trials is used. -/
theorem selected_trial {t : Fin r → X} (ht : t ∈ (trials P.draw r).support)
    (hd : P.Covers d) (hgood : ∃ i, P.good d V B (t i))
    (score : Fin r → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (calibration : ∀ i, P.accept (t i) → score i ≤ C * (P.p d (t i) * V (t i))) :
    ∃ i, select (fun i => P.accept (t i)) score = some i ∧
      P.accept (t i) ∧ score i ≤ C * (2 * B) ∧
      P.b / 2 ≤ 2 * P.h * P.p d (t i) * P.H (t i) ∧
      2 * P.h * P.p d (t i) * P.H (t i) ≤ P.b := by
  obtain ⟨j, hj⟩ := hgood
  obtain ⟨i, hi, ha, hs⟩ := selected (ok := fun i => P.accept (t i)) score ⟨j, hj.1⟩
  exact ⟨i, hi, ha, (hs j hj.1).trans ((calibration j hj.1).trans
    (mul_le_mul_of_nonneg_left hj.2 hC)), P.rounded hd (Fintype.mem_piFinset.mp ht i) ha⟩

end Profile
end
end SFM.BaseField
