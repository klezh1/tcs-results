module

public import SFM.SlabLocalPair
public import SFM.SlabLocalMotion
public import SFM.SlabSlack
import Mathlib.Tactic.FieldSimp

/-!
# A single probe of the sum of the slab widths

The probe records a selected slab and a maximizing cross-atom ordered pair.
The orientation in the minimizing set is *not* observed. The retained
posterior is on rows, while the ordinary experiment law is on complete
physical outcomes. Their connection is the probability of each row/slab
cell. Further refinement by observed values or random choices is allowed.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Slab SlabSlack Movement
open scoped Classical
noncomputable section

variable {α ι σ β Ω A T L : Type*} [Fintype α] [Fintype ι] [Fintype σ]
  [DecidableEq α] [DecidableEq ι] [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β}

def total (v : Visit D r) : ℝ := ∑ s, v.L s

theorem total_nonneg (v : Visit D r) : 0 ≤ total v :=
  sum_nonneg fun s _ => v.width_nonneg s

def chance (v : Visit D r) (s : σ) := v.L s / total v

theorem chance_nonneg (v : Visit D r) (s : σ) : 0 ≤ chance v s :=
  div_nonneg (v.width_nonneg s) (total_nonneg v)

theorem chance_total (v : Visit D r) (h : 0 < total v) : ∑ s, chance v s = 1 := by
  simp only [chance, ← sum_div]
  exact div_self h.ne'

/-- A choice names two original labels in distinct atoms of the sampled slab. -/
structure Choice (D : Layout α ι σ) where
  slab : σ
  i : D.region slab
  j : D.region slab
  separated : (i, j) ∈ pairs D slab

variable {ν : SlabSlack.Law Ω} {V : Ω → Visit D r} [Fintype A]

/-- A refinement of width-proportional sampling. Only positive retained
paths have correctness obligations. On other paths the decoder can give
any fixed eligible choice. -/
structure Probe (ν : SlabSlack.Law Ω) (V : Ω → Visit D r)
    (A T : Type*) [Fintype A] where
  μ : Resample.Law A
  G : A → Prop
  τ : A → T
  row : A → Ω
  pick : T → Choice D
  positive : 0 < prob μ.p G
  present : ∀ a, 0 < μ.p a → G a → row a ∈ ν.support
  sample : ∀ o ∈ ν.support, ∀ s, prob μ.p (fun a =>
    G a ∧ row a = o ∧ (pick (τ a)).slab = s) / prob μ.p G =
      ν.prob o * chance (V o) s
  winner : ∀ a, 0 < μ.p a → G a →
    let c := pick (τ a)
    Winner (V (row a)) c.slab c.i c.j

namespace Probe
variable (P : Probe ν V A T)

def slab (a : A) := (P.pick (P.τ a)).slab

def conditional : Resample.Law A where
  p a := P.μ.p a * flag P.G a / prob P.μ.p P.G
  nonneg a := div_nonneg (mul_nonneg (P.μ.nonneg a)
    (by unfold flag; split <;> simp)) P.positive.le
  total := by rw [← sum_div]; exact div_self P.positive.ne'

theorem conditional_eq (F : A → ℝ) :
    avg P.conditional F = retained P.μ P.G F := by
  simp only [avg, conditional, retained, div_mul_eq_mul_div, mul_assoc, sum_div]

theorem support {a : A} (ha : 0 < P.conditional.p a) : 0 < P.μ.p a ∧ P.G a := by
  have hg : P.G a := by
    by_contra hn
    simp [conditional, flag, hn] at ha
  exact ⟨(P.μ.nonneg a).lt_of_ne (fun h => by simp [conditional, ← h] at ha), hg⟩

theorem row_mem {a : A} (ha : 0 < P.conditional.p a) : P.row a ∈ ν.support :=
  P.present a (P.support ha).1 (P.support ha).2

theorem cell (o : Ω) (ho : o ∈ ν.support) (s : σ) :
    prob P.conditional.p (fun a => P.row a = o ∧ P.slab a = s) =
      ν.prob o * chance (V o) s := by
  rw [← P.sample _ ho, prob, prob, sum_div]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : P.G a <;> by_cases he : P.row a = o ∧ (P.pick (P.τ a)).slab = s <;>
    simp [conditional, flag, h, slab, he]

theorem sampled {a : A} (ha : 0 < P.conditional.p a) :
    0 < chance (V (P.row a)) (P.slab a) := by
  have h : 0 < prob P.conditional.p (fun b => P.row b = P.row a ∧ P.slab b = P.slab a) := by
    unfold prob
    refine sum_pos' (fun b _ => mul_nonneg (P.conditional.nonneg b)
      (by unfold flag; split <;> simp)) ⟨a, mem_univ _, ?_⟩
    simpa [flag] using ha
  rw [P.cell _ (P.row_mem ha)] at h
  exact pos_of_mul_pos_right h (ν.nonneg _ (P.row_mem ha))

theorem average (F : Ω → σ → ℝ) :
    avg P.conditional (fun a => F (P.row a) (P.slab a)) =
      ν.mean (fun o => ∑ s, chance (V o) s * F o s) := by
  classical
  have hr : ν.mean (fun o => ∑ s, chance (V o) s * F o s) =
      ∑ o ∈ ν.support, ∑ s, prob P.conditional.p (fun a =>
        P.row a = o ∧ P.slab a = s) * F o s := by
    refine sum_congr rfl fun o ho => ?_
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by rw [P.cell o ho, mul_assoc]
  rw [hr]
  simp only [prob, sum_mul]
  rw [sum_comm (s := ν.support)]
  simp_rw [sum_comm (s := ν.support)]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rcases (P.conditional.nonneg a).eq_or_lt with hz | hp
  · simp only [← hz, zero_mul, sum_const_zero]
  rw [sum_eq_single_of_mem (P.slab a) (mem_univ _)]
  · rw [sum_eq_single_of_mem (P.row a) (P.row_mem hp)]
    · simp [flag]
    · intro o _ h
      simp [flag, Ne.symm h]
  · intro s _ h
    simp [flag, Ne.symm h]

theorem row_mean (hpos : ∀ o ∈ ν.support, 0 < total (V o)) (F : Ω → ℝ) :
    avg P.conditional (fun a => F (P.row a)) = ν.mean F := by
  rw [P.average (fun o _ => F o)]
  refine sum_congr rfl fun o ho => ?_
  dsimp only
  rw [← sum_mul, chance_total (V o) (hpos o ho), one_mul]

def left (t : T) (a : A) : Bool := decide ((P.pick t).i.val ∈ (V (P.row a)).X)
def right (t : T) (a : A) : Bool := decide ((P.pick t).j.val ∈ (V (P.row a)).X)
def success : A → Prop := event P.τ P.G P.left P.right

theorem success_bound {k : ℝ} (hk : ∀ s, ((D.region s).card : ℝ) ≤ k)
    (hc : ∀ o ∈ ν.support, ∀ s, Calibrated (V o) s)
    {a : A} (ha : 0 < P.conditional.p a) (he : P.success a) :
    (V (P.row a)).L (P.slab a) ≤ 2 * k ^ 2 *
      cost (V (P.row a)) (P.slab a) (V (P.row a)).X := by
  obtain ⟨hh, hg⟩ := P.support ha
  apply winner_bound _ _ (hk _) (hc _ (P.row_mem ha) _) (P.winner a hh hg)
  · exact of_decide_eq_true he.2.1
  · exact of_decide_eq_false he.2.2

end Probe

/-- Bound the charge from sampling proportionally to one world's widths,
including the slabs of zero width. -/
def bill (k θ : ℝ) (v : Visit D r) (s : σ) :=
  2 * k ^ 2 * (cost v s v.X / θ) / chance v s

theorem bill_average (k : ℝ) {θ : ℝ} (hp : 0 < θ) (v : Visit D r) :
    ∑ s, chance v s * bill k θ v s ≤ 2 * k ^ 2 * (v.slack / θ) := by
  calc
    _ ≤ ∑ s, 2 * k ^ 2 * (cost v s v.X / θ) := by
      refine sum_le_sum fun s _ => ?_
      unfold bill
      rcases (chance_nonneg v s).eq_or_lt with hz | hn
      · rw [← hz, zero_mul]
        exact mul_nonneg (by positivity) (div_nonneg (cost_nonneg v _ _) hp.le)
      · rw [mul_div_cancel₀ _ hn.ne']
    _ ≤ _ := by
      rw [← mul_sum, ← sum_div]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sum_le_slack v) hp.le)
        (by positivity)

namespace Probe
variable (P : Probe ν V A T)

theorem weighted {k : ℝ} {θ : Ω → ℝ}
    (hθ : ∀ o ∈ ν.support, 0 < θ o)
    (hpos : ∀ o ∈ ν.support, 0 < total (V o))
    (hk : ∀ s, ((D.region s).card : ℝ) ≤ k)
    (hc : ∀ o ∈ ν.support, ∀ s, Calibrated (V o) s) :
    avg P.conditional (fun a =>
      total (V (P.row a)) / θ (P.row a) * flag P.success a) ≤
      2 * k ^ 2 * ν.nav θ (fun o => (V o).slack) := by
  calc
    _ ≤ avg P.conditional (fun a => bill k (θ (P.row a)) (V (P.row a)) (P.slab a)) := by
      apply avg_mono
      intro a ha
      have hp := hθ _ (P.row_mem ha)
      have ht := hpos _ (P.row_mem ha)
      by_cases he : P.success a
      · rw [flag, ite_eq_left he, mul_one, bill, le_div_iff₀ (P.sampled ha), chance]
        rw [div_mul_div_comm, mul_comm (total _), mul_div_mul_right _ _ ht.ne']
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (P.success_bound hk hc ha he) hp.le
      · rw [flag, ite_eq_right he, mul_zero, bill]
        exact div_nonneg (mul_nonneg (by positivity)
          (div_nonneg (cost_nonneg _ _ _) hp.le)) (chance_nonneg _ _)
    _ ≤ _ := by
      rw [P.average (fun o s => bill k (θ o) (V o) s)]
      change _ ≤ 2 * k ^ 2 * ν.mean (fun o => (V o).slack / θ o)
      rw [← ν.mean_mul]
      exact ν.mono (fun o ho => bill_average k (hθ o ho) _)

theorem weighted_proxy {k ε : ℝ} {θ : Ω → ℝ}
    (hθ : ∀ o ∈ ν.support, 0 < θ o)
    (hpos : ∀ o ∈ ν.support, 0 < total (V o))
    (hk : ∀ s, ((D.region s).card : ℝ) ≤ k)
    (hc : ∀ o ∈ ν.support, ∀ s, Calibrated (V o) s)
    (hosc : ∀ o ∈ ν.support, ∀ p ∈ ν.support,
      |total (V o) / θ o - total (V p) / θ p| ≤ ε) :
    ν.nav θ (fun o => total (V o)) * retained P.μ P.G (flag P.success) ≤
      2 * k ^ 2 * ν.nav θ (fun o => (V o).slack) + ε := by
  let W := fun o => total (V o) / θ o
  have hh := Resample.weighted_scalar P.conditional (fun a => W (P.row a))
    (flag P.success) (show (0 : ℝ) ≤ 1 from zero_le_one)
    (fun a b ha hb => hosc _ (P.row_mem ha) _ (P.row_mem hb))
    (fun a _ => by unfold flag; split <;> simp)
  change |avg P.conditional (fun a => W (P.row a) * flag P.success a) -
    avg P.conditional (fun a => W (P.row a)) * avg P.conditional (flag P.success)| ≤ ε * 1 at hh
  rw [P.row_mean hpos W, P.conditional_eq (flag P.success), mul_one] at hh
  have hw := P.weighted hθ hpos hk hc
  change avg P.conditional (fun a => W (P.row a) * flag P.success a) ≤ _ at hw
  change ν.mean W * _ ≤ _
  linarith only [(abs_le.mp hh).1, hw]

end Probe
end
end SFM.SlabLocal
