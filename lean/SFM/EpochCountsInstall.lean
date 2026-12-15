module
public import SFM.EpochCountsLive
public import SFM.EpochCountsSizes

/-!
# From the growing support lists to the actual installation count

The lists are indexed by the birth of an epoch. At any visit the
eligible cells can be read from the matched pairs selected up to that
visit. Each label is installed in at most one bundle per partition and
block size, even when a visit activates many cells simultaneously.
-/

@[expose] public section
namespace SFM.EpochCounts

open Finset Movement Resample Information Ticks Ticks.History Budget
open scoped Classical
noncomputable section

variable {Ω T L R E : Type*} [Fintype Ω] [Fintype R] [Fintype L] {H : History Ω T}
  {N n : ℕ} {s : Scale} {X : L → Ω → Bool} {r : R → ℝ}

theorem height_small (hL : Fintype.card L = n + 2) : height L ≤ matchingFactor n := by
  let c := clockExponent (n+2)
  have hc : 1 ≤ c := clockExponent_pos _
  have hl : Nat.clog 2 (Fintype.card L) ≤ c^2 :=
    Nat.clog_le_of_le_pow (hL.le.trans (clockExponent_suffices _))
  have hp := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := c)).le 2
  calc
    _ ≤ 2 * (2^c)^2 := by
      have hg : 1 ≤ (2 ^ c)^2 := Nat.one_le_pow 2 (2 ^ c) (Nat.one_le_pow c 2 (by decide))
      unfold height
      omega
    _ = 2^(1+c*2) := by rw [pow_add,pow_mul,pow_one]
    _ ≤ 2^(38*c*3) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by rw [pow_mul]; rfl

theorem multiplicity (hs : Sizes s n L R) :
    ((Fintype.card (ScaleIndex n) : ℝ) * height L * height L) ≤ s.p 1000 := by
  have h : (height L : ℝ) ≤ s.p 1 := (Nat.cast_le.mpr (height_small hs.labels)).trans hs.factor
  have h' : (Fintype.card (ScaleIndex n) : ℝ) ≤ s.p 1 := by
    apply le_trans _ hs.factor
    rw [Nat.cast_le, Fintype.card_fin]
    exact le_trans (by omega) (levels_small n)
  exact (mul_le_mul (mul_le_mul h' h (Nat.cast_nonneg _) (s.nn _)) h
    (Nat.cast_nonneg _) (mul_nonneg (s.nn _) (s.nn _))).trans
    (by rw [s.mul,s.mul]; exact s.mono (by decide))

namespace Levels
variable (M : Levels s H X E N n r)

/-- The actual increasing sequence of supports for a given birth time. -/
def growing (j : R) (a : Ω) (t u : ℕ) : Finset L :=
  univ.filter fun i => ∃ k, r j ≤ r k ∧ ∃ p ∈ (M k).pairs a,
    p.birth = t ∧ p.chosen ≤ u ∧ p.endpoint i

theorem growing_mem {j : R} {a : Ω} {t u : ℕ} {i : L} :
    i ∈ growing M j a t u ↔ ∃ k, r j ≤ r k ∧ ∃ p ∈ (M k).pairs a,
      p.birth = t ∧ p.chosen ≤ u ∧ p.endpoint i :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem grows (j : R) (a : Ω) (t : ℕ) : Monotone (growing M j a t) := by
  intro u v huv i hi
  obtain ⟨k,hk,p,hp,ht,hu,h⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _, k, hk, p, hp, ht, hu.trans huv, h⟩

theorem tagged {j : R} {a : Ω} {t u : ℕ} {i : L} (hi : i ∈ growing M j a t u) :
    (t,i) ∈ support M j a := by
  obtain ⟨k,hk,p,hp,ht,_,h⟩ := (mem_filter.mp hi).2
  refine mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,mem_union.mpr ?_⟩
  rcases h with rfl | rfl
  · exact Or.inl (mem_image.mpr ⟨p,hp,by rw [ht]⟩)
  · exact Or.inr (mem_image.mpr ⟨p,hp,by rw [ht]⟩)

theorem growing_size (j : R) (a : Ω) (t u : ℕ) :
    ((growing M j a t u).card : ℝ) ≤ atBirth M j a t := by
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun i => (t,i)) ?_ ?_)
  · intro i hi
    exact mem_filter.mpr ⟨tagged M hi,rfl⟩
  · exact fun _ _ _ _ he => (Prod.mk.inj he).2

/-- One deterministic choice of partition owners, fixed for each epoch.
The counting argument works independently of the padding property. -/
abbrev Owners (Ω R L : Type*) [Fintype L] (n : ℕ) :=
  Ω → R → ℕ → ScaleIndex n → Pass L → L → L

variable (O : Owners Ω R L n)

def machine (a : Ω) (j : R) (t : ℕ) (g : ScaleIndex n) (k : Pass L) : Counter L :=
  ⟨_, grows M j a t, O a j t g k⟩

def installed (a : Ω) (j : R) (t : ℕ) :=
  ∑ g, ∑ k, ∑ l, ∑ B ∈ (machine M O a j t g k).installed N l, (B.card : ℝ)

theorem local_installed (hs : Sizes s n L R) (a : Ω) (j : R) (t : ℕ) :
    installed M O a j t ≤ s.p 1000 * atBirth M j a t := by
  calc
    _ ≤ ∑ _ : ScaleIndex n, ∑ _ : Pass L, (height L : ℝ) * atBirth M j a t := by
      refine sum_le_sum fun g _ => sum_le_sum fun k _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (growing_size M j a t N) (Nat.cast_nonneg _))
      exact_mod_cast (machine M O a j t g k).total N
    _ = Fintype.card (ScaleIndex n) * (height L : ℝ) * height L * atBirth M j a t := by
      rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin (height L),
        nsmul_eq_mul,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (multiplicity hs) (Nat.cast_nonneg _)

def low (a : Ω) :=
  ∑ j with r j ≤ s.p (-960000), ∑ t ∈ range (N+1), installed M O a j t

theorem low_path (hs : Sizes s n L R) (a : Ω) :
    low M O a ≤ s.p 1000 * ∑ j, size M j a := by
  rw [mul_sum]
  refine le_trans (b := ∑ j with r j ≤ s.p (-960000), s.p 1000 * size M j a)
    (sum_le_sum fun j _ => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => mul_nonneg (s.nn _) (Nat.cast_nonneg _))
  refine (sum_le_sum fun t _ => local_installed M O hs a j t).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (local_total M j a) (s.nn _)

theorem low_expected [Fintype E] (hs : Sizes s n L R) :
    avg H.μ (low M O) ≤ s.p 63776000 :=
  installations M hs _ (fun a _ => low_path M O hs a)

end Levels
end
end SFM.EpochCounts
