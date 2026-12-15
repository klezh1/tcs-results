module
public import SFM.RelativeGainMixture
public import SFM.RelativeGainPressure

/-!
# The retained channel of a randomized ordinary test

A pair of public tapes is uniformly chosen, then a finite experiment is
run at the ordinary prior. Only the law on positive retained states must
match the cell sampler. The reported field can omit part of the transcript.
-/

@[expose] public section
namespace SFM.RelativeGain
open Finset Resample Movement PressureAssembly
open scoped Classical
noncomputable section

variable {Ω V T U Y O D : Type*}
  [Fintype Ω] [Fintype V] [Fintype O] [Fintype Y]
  (μ : Law Ω) (G : Ω → Prop) (row : Ω → O) (C : Channel O T U Y)

/-- Equality of the retained launch prior and the channel's row law. -/
def OnRow : Prop := ∀ f : O → ℝ, retained μ G (fun a => f (row a)) = C.priorMean f

/-- For every fixed tape, read the retained joint law before averaging
over the independent tape choices. -/
def InSetting (π : V → Ω) (q : T × U → Law V) (t : T × U → V → Y) : Prop :=
  ∀ s, ∀ f : O → Y → ℝ,
    retained (q s) (fun x => G (π x)) (fun x => f (row (π x)) (t s x)) =
      C.priorMean (fun o => ∑ y, C.chance s.1 s.2 o y * f o y)

namespace OnRow

variable {μ G row C} (h : OnRow μ G row C)
include h

theorem reports [Fintype D] (K : T × U → Ω → Law D) (report : T × U → D → Y)
    (hs : ∀ s x, 0 < μ.p x → G x → ∀ f : Y → ℝ,
      avg (K s x) (fun d => f (report s d)) = ∑ y, C.chance s.1 s.2 (row x) y * f y) :
    InSetting G row C Prod.fst (fun s => combine μ (K s)) (fun s v => report s v.2) := by
  intro s f
  rw [← h, retained, retained, (combine_fst μ (K s)).probability, combine_mean]
  apply congrArg (· / prob μ.p G)
  refine sum_congr rfl fun x _ => ?_
  rcases (μ.nonneg x).eq_or_lt with hx | hx
  · simp only [← hx, zero_mul]
  by_cases hg : G x
  · simpa only [flag, hg, ite_true, one_mul] using
      congrArg (μ.p x * ·) (hs s x hx hg (f (row x)))
  · simp [flag, hg, avg]

theorem direct (K : T × U → Ω → Law Y)
    (hs : ∀ s x, 0 < μ.p x → G x → ∀ y, (K s x).p y = C.chance s.1 s.2 (row x) y) :
    InSetting G row C Prod.fst (fun s => combine μ (K s)) (fun _ v => v.2) :=
  h.reports K (fun _ => id) fun s x hx hg f => by
    simp only [avg, id_eq, hs s x hx hg]

end OnRow

variable [Fintype T] [Fintype U] [Nonempty T] [Nonempty U]

def uniform (S : Type*) [Fintype S] [Nonempty S] : Law S where
  p _ := 1 / Fintype.card S
  nonneg _ := by positivity
  total := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self]
    exact (Nat.cast_pos.mpr (Fintype.card_pos (α := S))).ne'

theorem uniform_pair (f : T × U → ℝ) :
    (Fintype.card T : ℝ) * Fintype.card U * avg (uniform _) f = ∑ t, ∑ u, f (t,u) := by
  rw [avg, Fintype.sum_prod_type]
  simp only [uniform, Fintype.card_prod, Nat.cast_mul, ← mul_sum, ← mul_assoc]
  have ht : 0 < (Fintype.card T : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu : 0 < (Fintype.card U : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mul_one_div, div_self (mul_pos ht hu).ne', one_mul]

theorem InSetting.realizes {G : Ω → Prop} {row : Ω → O} {C : Channel O T U Y} {π : V → Ω} {q : T × U → Law V}
    {t : T × U → V → Y} (h : InSetting G row C π q t)
    (p : ∀ i, Projects μ (q i) π) :
    Realizes (combine (uniform (T × U)) q) (fun x => t x.1 x.2)
      (fun x => G (π x.2)) (fun x => row (π x.2)) C := by
  intro f
  have hh : ∀ s, avg (q s) (fun x => flag G (π x) * f (row (π x)) (t s x)) / prob μ.p G =
      ∑ o, C.prior o * ∑ y, C.chance s.1 s.2 o y * f o y := by
    intro s
    rw [← (p s).probability]
    exact h s f
  have ht : 0 < (Fintype.card T : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu : 0 < (Fintype.card U : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply mul_left_cancel₀ (mul_pos ht hu).ne'
  rw [C.disintegrate, retained, (combine_projects μ _ q π p).probability, combine_mean,
    ← avg_div, uniform_pair]
  exact sum_congr rfl fun z _ => sum_congr rfl fun u _ => hh (z,u)

end
end SFM.RelativeGain
