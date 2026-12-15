module

public import SFM.Exclusion
public import SFM.Budget

/-!
# A prior-dependent list of slabs at birth

On each possible input a slab is useful if fewer than m slab minima are
strictly smaller. At least m slabs are useful whenever there are that
many slabs. A greedy hitting argument on the finite birth prior gives
a fixed list with the same tail guarantee as independent sampling. Its
only inputs are the prior and the public geometry. The policy will query
the chosen slab minima on the actual input.
-/

@[expose] public section
namespace SFM.FilterTail
open Finset Movement Resample
open scoped Classical
noncomputable section

variable {Ω ι : Type*} [Fintype ι]

def below (v : ι → ℝ) (b : ℝ) : Finset ι := univ.filter (fun i => v i < b)

def good (v : ι → ℝ) (m : ℕ) (i : ι) : Prop := (below v (v i)).card < m

/-- Strict inequality makes tied minima harmless. -/
theorem many (v : ι → ℝ) {m : ℕ} (hm : m ≤ Fintype.card ι) :
    m ≤ (univ.filter (good v m)).card := by
  by_cases h : ∀ i, good v m i
  · simpa [h] using hm
  push Not at h
  have hb : (univ.filter (fun i => ¬good v m i)).Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image _ v hb
  have hn : m ≤ (below v (v i)).card := le_of_not_gt (mem_filter.mp hi).2
  apply hn.trans (card_le_card _)
  intro j hj
  have hji := (mem_filter.mp hj).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  exact Classical.byContradiction fun he => hji.not_ge (hmin j (mem_filter.mpr ⟨mem_univ _, he⟩))

theorem good_at {v : ι → ℝ} {m : ℕ} {i : ι} {U : ℝ} (h : good v m i)
    (hu : U ≤ v i) : (below v U).card < m := by
  apply lt_of_le_of_lt _ h
  exact card_le_card (fun j hj =>
    mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hj).2 hu⟩)

variable [Fintype Ω] (μ : Law Ω) (v : Ω → ι → ℝ)

/-- A possible world is still unhit if no trial has reached the low tail. -/
def missed (m : ℕ) (s : List ι) (a : Ω) : Prop :=
  ∀ i ∈ s, ¬good (v a) m i

theorem one_step {m : ℕ} (hm : m ≤ Fintype.card ι) (s : List ι) :
    ∑ i, prob μ.p (missed v m (i :: s)) ≤
      (Fintype.card ι - (m : ℝ)) * prob μ.p (missed v m s) := by
  unfold prob
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sum, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg a)
  by_cases h : missed v m s a
  · rw [flag, ite_eq_left h, mul_one]
    have hcon (i) : missed v m (i :: s) a ↔ ¬ good (v a) m i :=
      ⟨fun z => z i List.mem_cons_self, fun z j hj => by
        rcases List.mem_cons.mp hj with rfl | h'
        · exact z
        · exact h j h'⟩
    simp only [flag, hcon, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hadd := card_filter_add_card_filter_not (s := univ) (good (v a) m)
    rw [card_univ] at hadd
    have hmany := many (v a) hm
    rw [le_sub_iff_add_le]
    exact_mod_cast (show (univ.filter (fun i => ¬ good (v a) m i)).card + m ≤
      Fintype.card ι by omega)
  · have hn (i : ι) : ¬ missed v m (i :: s) a :=
      fun z => h (fun j hj => z j (List.mem_cons_of_mem _ hj))
    simp [flag, h, hn]

theorem extend {m : ℕ} (hm : m ≤ Fintype.card ι) (hp : 0 < Fintype.card ι)
    (s : List ι) :
    ∃ i, prob μ.p (missed v m (i :: s)) ≤
      (1 - (m : ℝ) / Fintype.card ι) * prob μ.p (missed v m s) := by
  obtain ⟨i, _, hi⟩ := exists_min_image (univ : Finset ι)
    (fun j => prob μ.p (missed v m (j :: s))) (card_pos.mp (by simpa))
  refine ⟨i, ?_⟩
  have h := (sum_le_sum hi).trans (one_step μ v hm s)
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  have hn := Nat.cast_pos (α := ℝ) |>.mpr hp
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hn.ne']
  exact h

theorem choose_list {m : ℕ} (hm : m ≤ Fintype.card ι) (hp : 0 < Fintype.card ι)
    (t : ℕ) :
    ∃ s : List ι, s.length = t ∧
      prob μ.p (missed v m s) ≤ Real.exp (-((t : ℝ) * m / Fintype.card ι)) := by
  induction t with
  | zero =>
    exact ⟨[], rfl, by simpa using prob_le_one μ.nonneg μ.total (missed v m [])⟩
  | succ t ih =>
    obtain ⟨s, hlen, hb⟩ := ih
    obtain ⟨i, hi⟩ := extend μ v hm hp s
    refine ⟨i :: s, by simp [hlen], hi.trans ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul, add_div, neg_add_rev, Real.exp_add]
    refine mul_le_mul ?_ hb (prob_nonneg μ.nonneg _) (Real.exp_pos _).le
    simpa [sub_eq_add_neg, add_comm] using
      Real.add_one_le_exp (-((m : ℝ) / Fintype.card ι))

/-- The incumbent may be updated by extra public measurements or by
further profitable tests before the exclusion is made. -/
theorem tail {m t : ℕ} {r : ℝ}
    (hm : (Fintype.card ι : ℝ) * r ≤ t * (m : ℝ)) :
    ∃ s : List ι, s.length ≤ t ∧
      ∀ U : Ω → ℝ, (∀ a, ∀ i ∈ s, U a ≤ v a i) →
        prob μ.p (fun a => m < (below (v a) (U a)).card) ≤ Real.exp (-r) := by
  rcases le_or_gt (Fintype.card ι) m with h | h
  · refine ⟨[], Nat.zero_le _, fun U _ => ?_⟩
    have hn (a) : ¬m < (below (v a) (U a)).card :=
      not_lt.mpr ((card_le_univ _).trans h)
    simp only [prob, flag, ite_eq_right (hn _), mul_zero, sum_const_zero]
    exact (Real.exp_pos _).le
  have hp : 0 < Fintype.card ι := (Nat.zero_le m).trans_lt h
  obtain ⟨s, hlen, hb⟩ := choose_list μ v h.le hp t
  refine ⟨s, hlen.le, fun U hU => ?_⟩
  have hn : r ≤ t * (m : ℝ) / Fintype.card ι := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hp), mul_comm]; exact hm
  refine le_trans ?_ (hb.trans (Real.exp_le_exp.mpr (neg_le_neg hn)))
  exact prob_mono μ.nonneg fun a ha i hi hg =>
    (good_at hg (hU a i hi)).not_ge ha.le

end
end SFM.FilterTail
