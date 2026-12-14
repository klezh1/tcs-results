module

public import Precision.Triple.Weights

/-!
The square system on the active vertices has trivial kernel. The same
three-step recurrence that gives the large denominator controls all
solutions of the homogeneous chain.
-/

@[expose] public section
namespace Precision.Triple
open Finset

variable {h i a b c : ℕ}

/-- Two zero-sum initial pairs and the final zero determine the chain. -/
theorem chain_unique (g : ℕ → ℚ) (ha : g 0 + g 1 = 0) (hb : g 1 + g 2 = 0)
    (hs : ∀ j, j+3 ≤ h → g j + g (j+2) + g (j+3) = 0) (he : g h = 0) :
    ∀ j ≤ h, g j = 0 := by
  have form (j : ℕ) (hj : j ≤ h) : g j = (-1 : ℚ)^j * D j * g 0 := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      match j with
      | 0 => simp
      | 1 => simp; linarith
      | 2 => norm_num; linarith
      | k+3 =>
        have eq := hs k hj
        rw [ih k (by omega) (by omega), ih (k+2) (by omega) (by omega)] at eq
        rw [D_step, Nat.cast_add]
        simp only [pow_succ] at eq ⊢
        linarith
  have hz : g 0 = 0 := by
    rw [form h le_rfl] at he
    exact (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Dq_pos h).ne')
  intro j hj
  rw [form j hj, hz, mul_zero]

def Kernel (h : ℕ) (z : ℕ → ℚ) : Prop :=
  (∀ i, h+8 ≤ i → z i = 0) ∧ ∀ i < h+8, ∑ v ∈ raw h i, z v = 0

theorem Kernel.row {z : ℕ → ℚ} (hz : Kernel h z) (hh : 6 ≤ h)
    (s : Shape h i a b c) : z a + z b + z c = 0 := by
  have hi : i < h+8 := by unfold Shape at s; omega
  obtain ⟨d,e,f,eq,t⟩ := raw_shape hi
  obtain ⟨hab,hbc,_⟩ := s.ordered hh
  obtain ⟨rfl,rfl,rfl⟩ : d = a ∧ e = b ∧ f = c := by
    unfold Shape at s t
    omega
  have sum := hz.2 i hi
  rwa [eq, sum_insert (by simp [hab.ne, (hab.trans hbc).ne]),
    sum_insert (by simp [hbc.ne]), sum_singleton, ← add_assoc] at sum

theorem Kernel.opening {z : ℕ → ℚ} (hz : Kernel h z) (hh : 6 ≤ h) :
    z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0 := by
  have ha := hz.row hh (show Shape h (h+4) 0 1 2 by simp [Shape])
  have hb := hz.row hh (show Shape h (h+5) 0 3 (h+10) by simp [Shape])
  have hc := hz.row hh (show Shape h (h+6) 1 3 (h+11) by simp [Shape])
  have hd := hz.row hh (show Shape h (h+7) 2 3 (h+12) by simp [Shape])
  rw [hz.1 _ (show h+8 ≤ h+10 by omega)] at hb
  rw [hz.1 _ (show h+8 ≤ h+11 by omega)] at hc
  rw [hz.1 _ (show h+8 ≤ h+12 by omega)] at hd
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem Kernel.chain {z : ℕ → ℚ} (hz : Kernel h z) (hh : 6 ≤ h) :
    ∀ j < h, z (j+4) = 0 := by
  let g := fun j => if j < h then z (j+4) else 0
  have hg (j : ℕ) (hj : j < h) : g j = z (j+4) := ite_eq_left hj
  have he : g h = 0 := ite_eq_right (lt_irrefl _)
  have ho := hz.opening hh
  have ha : g 0 + g 1 = 0 := by
    rw [hg _ (by omega), hg _ (by omega)]
    have eq := hz.row hh (show Shape h (h+3) 0 4 5 by simp [Shape])
    rwa [ho.1, zero_add] at eq
  have hb : g 1 + g 2 = 0 := by
    rw [hg _ (by omega), hg _ (by omega)]
    have eq := hz.row hh (show Shape h (h+2) 1 5 6 by simp [Shape])
    rwa [ho.2.1, zero_add] at eq
  have hs (j : ℕ) (hj : j+3 ≤ h) : g j + g (j+2) + g (j+3) = 0 := by
    rw [hg _ (by omega), hg _ (by omega)]
    rcases hj.eq_or_lt with hj | hj
    · rw [hj, he, show j+4 = h+1 by omega, show j+2+4 = h+3 by omega]
      have eq := hz.row hh (show Shape h 4 (h+1) (h+3) (h+9) by simp [Shape])
      rwa [hz.1 _ (show h+8 ≤ h+9 by omega)] at eq
    · rw [hg _ hj]
      apply hz.row (i := h+1-j) hh
      unfold Shape
      iterate 5 right
      left
      omega
  intro j hj
  rw [← hg _ hj]
  exact chain_unique g ha hb hs he j hj.le

theorem Kernel.closing {z : ℕ → ℚ} (hz : Kernel h z) (hh : 6 ≤ h) :
    z (h+4) = 0 ∧ z (h+5) = 0 ∧ z (h+6) = 0 ∧ z (h+7) = 0 := by
  have ha := hz.row hh (show Shape h 0 (h+3) (h+4) (h+5) by simp [Shape])
  have hb := hz.row hh (show Shape h 1 (h+2) (h+4) (h+6) by simp [Shape])
  have hc := hz.row hh (show Shape h 2 (h+4) (h+7) (h+8) by simp [Shape])
  have hd := hz.row hh (show Shape h 3 (h+5) (h+6) (h+7) by simp [Shape])
  have hl := hz.chain hh (h-1) (by omega)
  have hp := hz.chain hh (h-2) (by omega)
  rw [show h-1+4 = h+3 by omega] at hl
  rw [show h-2+4 = h+2 by omega] at hp
  rw [hz.1 _ le_rfl] at hc
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem Kernel.zero {z : ℕ → ℚ} (hz : Kernel h z) (hh : 6 ≤ h) (i : ℕ) : z i = 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ (4 ≤ i ∧ i < h+4) ∨
      i = h+4 ∨ i = h+5 ∨ i = h+6 ∨ i = h+7 ∨ h+8 ≤ i by omega) with
    rfl | rfl | rfl | rfl | hi | rfl | rfl | rfl | rfl | hi
  · exact (hz.opening hh).1
  · exact (hz.opening hh).2.1
  · exact (hz.opening hh).2.2.1
  · exact (hz.opening hh).2.2.2
  · rw [← Nat.sub_add_cancel hi.1]
    exact hz.chain hh _ (by omega)
  · exact (hz.closing hh).1
  · exact (hz.closing hh).2.1
  · exact (hz.closing hh).2.2.1
  · exact (hz.closing hh).2.2.2
  · exact hz.1 i hi

theorem price_unique (hh : 6 ≤ h) (z : ℕ → ℚ) (ht : ∀ i, h+8 ≤ i → z i = 0)
    (hs : ∀ i < h+8, ∑ v ∈ raw h i, z v = 1) : z = wt h := by
  have hz : Kernel h (fun i => z i - wt h i) := by
    constructor
    · intro i hi
      exact sub_eq_zero.mpr ((ht i hi).trans (wt_tail hi).symm)
    · intro i hi
      rw [sum_sub_distrib, hs i hi, raw_price hh hi, sub_self]
  funext i
  exact sub_eq_zero.mp (hz.zero hh i)

end Precision.Triple
