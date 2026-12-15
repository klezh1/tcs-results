module
public import SFM.EpochCountsInstall
public import SFM.CenterUpdateOrdinary

/-!
# A finite dyadic support grid and its exterior ladder

All times are indexed by the public history. The same collection of
supports drives both the counting proof and the extension of signed
drift. It is harmless to retain the proposed overshoot at a terminal
visit in the increasing sequence.
-/

@[expose] public section
namespace SFM.EpochCounts

open Finset Movement Resample Information Ticks Ticks.History Budget CenterUpdate
open scoped Classical
noncomputable section

/-- Only the ascending prefix through last is used by the calendar. -/
structure Grid (s : Scale) (n : ℕ) where
  last : ℕ
  r : ℕ → ℝ
  length : last + 1 ≤ Nat.log 2 (n^3) + 8
  lower : s.p (-16000256) / 2 ≤ r 0
  upper : r 0 ≤ s.p (-16000256)
  double : ∀ t, r (t+1) = 2 * r t
  peak : r last = 4

variable {s : Scale} {N n : ℕ}

theorem grid (hn : 2 ≤ n) (hs : s.n = (n:ℝ)) : Nonempty (Grid s n) := by
  have hh := direct_floor hs (le_refl _) ((s.small (by decide : (-32000032:ℤ) < 0)).trans
    (by norm_num : (1:ℝ)/32 ≤ 1)) 0
  rw [mul_one, abs_zero, zero_div, add_zero] at hh
  have h₁ : 1 / (n:ℝ)^3 ≤ s.p (-16000256) / 2 :=
    (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 8) (by positivity)).trans hh
  have h₂ : s.p (-16000256) / 2 ≤ 2 := by
    linarith only [s.small (show (-16000256:ℤ) < 0 by decide)]
  obtain ⟨j,hj,hj'⟩ := InformationCost.round_up hn h₁ h₂
  refine ⟨j.val + 1, fun t => 2^t * InformationCost.unit j, ?_, ?_, ?_, ?_, ?_⟩
  · have h := j.isLt
    omega
  · simpa only [pow_zero, one_mul] using hj
  · rw [pow_zero,one_mul]
    linarith only [hj']
  · intro t
    rw [pow_succ', mul_assoc]
  · rw [pow_succ', mul_assoc, InformationCost.unit, mul_div_cancel₀ _ (by positivity)]
    norm_num

namespace Grid
variable (D : Grid s n)

abbrev Radius := Fin (D.last + 1)

def radius (k : D.Radius) := D.r k.val

def index (t : ℕ) : D.Radius := ⟨min t D.last, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem at_index {t : ℕ} (ht : t ≤ D.last) : D.radius (D.index t) = D.r t := by
  simp only [radius, index, min_eq_left ht]

theorem card : Fintype.card D.Radius ≤ Nat.log 2 (n^3) + 8 := by
  rw [Fintype.card_fin]
  exact D.length

theorem positive (t : ℕ) : 0 < D.r t := by
  induction t with
  | zero => exact (half_pos (s.positive _)).trans_le D.lower
  | succ t ih => rw [D.double]; positivity

theorem increasing : Monotone D.r :=
  monotone_nat_of_le_succ fun k => by rw [D.double]; linarith only [D.positive k]

theorem low (k : D.Radius) : s.p (-16000256) / 2 ≤ D.radius k :=
  D.lower.trans (D.increasing (Nat.zero_le _))

theorem high (k : D.Radius) : D.radius k ≤ 8 :=
  (D.increasing (Nat.le_of_lt_succ k.isLt)).trans (by rw [D.peak]; norm_num)

theorem range_small (h : (matchingFactor n : ℝ) ≤ s.p 1) :
    (Fintype.card D.Radius : ℝ) ≤ s.p 1 :=
  (Nat.cast_le.mpr (D.card.trans (levels_small n))).trans h

end Grid

variable {α : Type*} [Fintype α] {D : Grid s n}

/-- Supports grow in time and shrink with the support radius. The two
fixed labels are always exterior, so one retained label suffices here. -/
structure Stack (D : Grid s n) (α : Type*) [Fintype α] where
  support : D.Radius → ℕ → Finset α
  grows : ∀ k, Monotone (support k)
  nested : ∀ j k, D.radius j ≤ D.radius k → ∀ t, support k t ⊆ support j t
  exterior : ∀ k t, ((support k t)ᶜ).Nonempty

namespace Stack
variable (S : Stack D α) (t : ℕ)

def Live := ∀ k, s.p 16 * (D.radius k)^2 * (S.support k t).card ≤ 1

theorem top_empty (h : S.Live t) : S.support (D.index D.last) t = ∅ := by
  by_contra he
  have hp : (1:ℝ) ≤ (S.support (D.index D.last) t).card :=
    by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr (ne_empty_iff_nonempty.mp he))
  have hn : 1 ≤ s.p 16 := s.pzero.symm.le.trans (s.mono (by decide))
  have hh := h (D.index D.last)
  rw [D.at_index le_rfl, D.peak] at hh
  linarith only [mul_le_mul hn hp one_pos.le (s.nn _), hh]

def ladder (h : S.Live t) : Ladder α where
  last := D.last
  r := D.r
  exterior k := (S.support (D.index k) t)ᶜ
  positive := D.positive
  nonempty k := S.exterior _ _
  next k _ := (D.double k).le
  nested k hk := by
    apply compl_subset_compl.mpr
    apply S.nested
    rw [D.at_index hk.le, D.at_index hk]
    exact D.increasing (Nat.le_succ _)
  top i := by simp only [S.top_empty t h, compl_empty, mem_univ]

end Stack

namespace Levels
variable {Ω T L E : Type*} [Fintype Ω] [Fintype L] {H : History Ω T}
  {X : L → Ω → Bool} (M : Levels s H X E N n D.radius)
  (a : Ω) (birth : ℕ) (id : α → L)

/-- Restrict the history to the labels kept at this birth. -/
def stack (fixed : α) (hf : ∀ k t, id fixed ∉ growing M k a birth t) : Stack D α where
  support k t := univ.filter fun i => id i ∈ growing M k a birth t
  grows k := fun _ _ h _ hi => mem_filter.mpr
    ⟨mem_univ _, grows M k a birth h (mem_filter.mp hi).2⟩
  nested j k hjk t := by
    intro i hi
    obtain ⟨l,hl,p,hp,ht,hu,h⟩ := (growing_mem M).mp (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,(growing_mem M).mpr
      ⟨l,hjk.trans hl,p,hp,ht,hu,h⟩⟩
  exterior k t := ⟨fixed,mem_compl.mpr fun h => hf k t (mem_filter.mp h).2⟩

end Levels
end
end SFM.EpochCounts
