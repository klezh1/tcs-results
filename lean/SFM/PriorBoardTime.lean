module

public import SFM.PriorBoard

/-!
# Choosing the horizon before the prior

We allow n^30 administrative steps between charges and n^50 observations
per batch. The graph padding is accounted for separately in the entropy
bound. All limits here are independent of the number of prior rows.
-/

@[expose] public section
namespace SFM.Prior.Control
open Finset Budget Movement RestrictionAudit InformationCost
open scoped Classical
noncomputable section

variable {n T : ℕ} {ι : Type} {H : Ground n → Type}

def duration (n : ℕ) := n^100
def failure (n : ℕ) : ℝ := 1 / (n:ℝ)^200

theorem load_bounds {s : Scale} (hs : s.n = n) (hn : 2 ≤ n)
    (large : 14 * logs n 108 ^ 3 ≤ s.p 1) :
    Bounds s (Index n) n 108 (horizon (Index n) (duration n)) := by
  have hc : Fintype.card (Index n) ≤ 2 * n := by simp [Index]; omega
  exact ⟨hs,hn,hc,horizon_le (Index n) (C := 100) hn hc le_rfl,large⟩

theorem failure_le (hn : 2 ≤ n) : (duration n : ℝ) * failure n ≤ 1 / 64 := by
  have hx : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have h : 64 ≤ (n : ℝ)^100 := calc
    _ = (2 : ℝ)^6 := by norm_num
    _ ≤ (n : ℝ)^6 := by gcongr
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  rw [duration, failure, Nat.cast_pow, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (by positivity) (by norm_num), one_mul, show 200 = 100 + 100 by rfl,
    pow_add]
  gcongr

theorem slots_fit {s : Scale} (hs : s.n = n) (hn : 2 ≤ n) {a : ℕ} (ha : a ≤ n^30) :
    (1 + s.p 63999968 * ((↑(n^30:ℕ) : ℝ) + 1) + a) * (↑(n^50:ℕ) : ℝ) ≤ duration n := by
  have hx : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx' : 1 ≤ (n : ℝ) := by linarith
  have hcap : s.p 63999968 ≤ (n : ℝ)^2 := by
    rw [← hs, pow_two, ← s.unit, s.mul]
    exact s.mono (by decide)
  have ha' : (a : ℝ) ≤ (n : ℝ)^30 := by exact_mod_cast ha
  have h₂ : 1 ≤ (n : ℝ)^2 := one_le_pow₀ hx'
  have h₃ : 1 ≤ (n : ℝ)^30 := one_le_pow₀ hx'
  have h₄ : 4 ≤ (n : ℝ)^18 := calc
    _ = (2:ℝ)^2 := by norm_num
    _ ≤ (n : ℝ)^2 := by gcongr
    _ ≤ _ := pow_le_pow_right₀ hx' (by decide)
  unfold duration
  push_cast
  rw [show 100 = 32 + 18 + 50 by rfl,pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [pow_add]
  have hh : (n:ℝ)^30 ≤ (n:ℝ)^32 := pow_le_pow_right₀ hx' (by decide)
  have hj : (n:ℝ)^2 ≤ (n:ℝ)^32 := pow_le_pow_right₀ hx' (by decide)
  have hk := mul_le_mul_of_nonneg_right hcap (show 0 ≤ (n:ℝ)^30 + 1 by positivity)
  have hℓ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (n:ℝ)^32 by positivity)
  linarith only [ha',h₂,h₃,hh,hj,hk,hℓ]

def countdown (s : Scale) (hn : 2 ≤ n) (rank : Node T ι H → ℕ) :
    Macro.Clock ι (SetAt n) (Board T ι H) where
  cap := s.p 63999968
  posted := posted
  rank := rank
  radius := n^30
  width := n^50
  stopped := stopped
  wide := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))

theorem room {s : Scale} (hs : s.n = n) (hn : 2 ≤ n) (ht : T = duration n)
    (rank : Node T ι H → ℕ) (r : Node T ι H)
    (hr : rank r ≤ n^30) (hp : posted r = 0) :
    (countdown s hn rank).reserve r ≤ T := by
  change (1 + (s.p 63999968 - posted r) * _ + ↑(rank r)) * _ ≤ _
  rw [hp, sub_zero]
  exact (slots_fit hs hn hr).trans_eq (congrArg Nat.cast ht.symm)

end
end SFM.Prior.Control
