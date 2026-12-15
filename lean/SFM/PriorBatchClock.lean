module

public import SFM.PriorBatchReturn

/-!
# A common observation horizon

Reserve room for a whole last batch, including overshoot. Between unit
charges an integer rank pays for bookkeeping. No information bound or
expectation is needed to terminate the construction.
-/

@[expose] public section
namespace SFM.InformationCost.Macro
open Prior
noncomputable section

variable {ι Q σ : Type}

structure Clock (ι Q σ : Type) where
  cap : ℝ
  posted : State ι Q σ → ℝ
  rank : State ι Q σ → ℕ
  radius : ℕ
  width : ℕ
  stopped : State ι Q σ → Prop
  wide : 1 ≤ width

namespace Clock

variable (c : Clock ι Q σ) (T : ℕ)
    (I : ℕ → State ι Q σ → Prop)
    {u v : State ι Q σ}

def done (r : State ι Q σ) := c.stopped r ∨ c.cap ≤ c.posted r

def reserve (r : State ι Q σ) : ℝ :=
  (1 + (c.cap - c.posted r) * ((c.radius : ℝ) + 1) + c.rank r) * c.width

def valid (t : ℕ) (r : State ι Q σ) :=
  I t r ∧ (c.done r ∨ (t : ℝ) + c.reserve r ≤ T)

def progress (u v : State ι Q σ) : Prop :=
  c.done v ∨ (¬ c.done u ∧
    ((c.posted u + 1 ≤ c.posted v ∧ c.rank v ≤ c.radius) ∨
      (c.posted u ≤ c.posted v ∧ c.rank v < c.rank u)))

theorem cost (hu : ¬ c.done u) : (c.width : ℝ) ≤ c.reserve u := by
  have hw : 0 ≤ c.cap - c.posted u := sub_nonneg.mpr (lt_of_not_ge
    (fun h => hu (.inr h))).le
  unfold reserve
  refine le_mul_of_one_le_left (by positivity) ?_
  have hm := mul_nonneg hw (show 0 ≤ (c.radius : ℝ) + 1 by positivity)
  linarith only [hm,Nat.cast_nonneg (α := ℝ) (c.rank u)]

theorem drop (hv : ¬ c.done v) (hp : c.progress u v) :
    c.reserve v + c.width ≤ c.reserve u := by
  obtain ⟨_,h⟩ := hp.resolve_left hv
  unfold reserve
  conv_lhs => rhs; rw [← one_mul (c.width : ℝ)]
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases h with ⟨hpay,hr⟩ | ⟨hpay,hr⟩
  · have hb := mul_le_mul_of_nonneg_right hpay (show 0 ≤ (c.radius : ℝ) + 1 by positivity)
    have hr' : (c.rank v : ℝ) ≤ c.radius := by exact_mod_cast hr
    linarith only [hb, hr', Nat.cast_nonneg (α := ℝ) (c.rank u)]
  · have hb := mul_le_mul_of_nonneg_right hpay (show 0 ≤ (c.radius : ℝ) + 1 by positivity)
    have hr' : (c.rank v : ℝ) + 1 ≤ c.rank u := by exact_mod_cast hr
    linarith only [hb, hr']

theorem final (hu : c.valid T I T u) : c.done u := by
  rcases hu.2 with h|h
  · exact h
  by_contra hn
  have hw : 1 ≤ (c.width : ℝ) := by exact_mod_cast c.wide
  linarith only [c.cost hn,hw,h]

theorem fits {t l : ℕ} (ht : t < T) (hu : c.valid T I t u)
    (hd : c.done u → l = 1) (hw : l ≤ c.width) : t + l ≤ T := by
  rcases hu.2 with h|h
  · rw [hd h]
    exact ht
  by_cases h' : c.done u
  · rw [hd h']
    exact ht
  have hw' : (l : ℝ) ≤ c.width := by exact_mod_cast hw
  have hb : (t : ℝ) + l ≤ T := by linarith only [h,c.cost h',hw']
  exact_mod_cast hb

theorem update {t l : ℕ} (hu : c.valid T I t u)
    (hw : l ≤ c.width) (hp : c.progress u v) (hi : I (t+l) v) : c.valid T I (t+l) v := by
  refine ⟨hi, or_iff_not_imp_left.mpr (fun hv => ?_)⟩
  have ho := hu.2.resolve_left (hp.resolve_left hv).1
  have hw' : (l : ℝ) ≤ c.width := by exact_mod_cast hw
  rw [Nat.cast_add]
  linarith only [c.drop hv hp,ho,hw']

end Clock
end
end SFM.InformationCost.Macro
