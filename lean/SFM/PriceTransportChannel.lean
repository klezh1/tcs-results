module
public import SFM.PriceTransportPosterior

/-!
# The ordinary law obtained by using the same observation channel

A branch may choose a signal only after several other adaptive choices.
Here its starting law is arbitrary. The retained distribution is the
conditional distribution on any positive-probability event.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset Movement Resample SlabSlack
open scoped Classical
noncomputable section

variable {Ω I : Type*} [Fintype Ω]

/-- A kernel on all worlds. For worlds that will contribute zero weight to
the price analysis its readings still have to be legal. -/
structure Channel (Ω I : Type*) where
  n : ℕ
  p : Ω → Fin n → ℝ
  nonneg : ∀ o j, 0 ≤ p o j
  total : ∀ o, ∑ j, p o j = 1
  observation : Ω → Fin n → ℕ
  value : Ω → Fin n → I → ℝ

namespace Channel
variable (K : Channel Ω I) (π : Resample.Law Ω)

abbrev State := Ω × Fin K.n

def full : Resample.Law K.State where
  p a := π.p a.1 * K.p a.1 a.2
  nonneg a := mul_nonneg (π.nonneg _) (K.nonneg _ _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, K.total, mul_one, π.total]

def observe (a : K.State) := K.observation a.1 a.2

def event (G : Ω → Prop) (a : K.State) := G a.1

theorem law (f : Ω → ℝ) :
    avg (K.full π) (fun a => f a.1) = avg π f := by
  rw [avg, Fintype.sum_prod_type]
  simp only [full, ← sum_mul, ← mul_sum, K.total, mul_one, avg]

theorem event_prob (G : Ω → Prop) :
    prob (K.full π).p (K.event G) = prob π.p G :=
  K.law π (flag G)

def restrict (G : Ω → Prop) (hG : 0 < prob π.p G) : SlabSlack.Law Ω where
  support := univ.filter G
  prob o := π.p o / prob π.p G
  nonneg o _ := div_nonneg (π.nonneg o) hG.le
  mass := by
    rw [← sum_div, sum_filter]
    have h : (∑ o, if G o then π.p o else 0) = prob π.p G := by
      simp only [prob, flag, mul_ite, mul_one, mul_zero]
    rw [h, div_self hG.ne']

def signal (ν : SlabSlack.Law Ω) : Signal ν I where
  n := K.n
  prob := K.p
  nonneg o _ := K.nonneg o
  total o _ := K.total o
  record := K.observation
  reading := K.value

def coupling (G : Ω → Prop) (hG : 0 < prob π.p G) :
    Coupling (K.signal (restrict π G hG)) (K.full π) K.observe (K.event G) where
  map a := (a.1, a.2)
  partition _ _ _ _ := Iff.rfl
  law f := by
    rw [avg, Fintype.sum_prod_type, retained, K.event_prob, avg, Fintype.sum_prod_type]
    refine (sum_coe_sort (restrict π G hG).support
      (fun o => ∑ j, (π.p o / prob π.p G) * K.p o j * f (o, j))).trans ?_
    simp only [restrict, full]
    rw [sum_filter, sum_div]
    apply sum_congr rfl
    intro o _
    by_cases ho : G o
    · simp only [ho, ite_true, flag, event, one_mul, sum_div, div_mul_eq_mul_div]
    · simp [flag, event, ho]

end Channel
end
end SFM.PriceTransport
