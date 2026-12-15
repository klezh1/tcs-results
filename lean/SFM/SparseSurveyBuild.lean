module
public import SFM.SparseSurvey
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Constructing the survey for each actual measured entry

All n²+1 row indices are public. Only occupied rows require work.
The mesh and parity classes are fixed without knowing the oracle.
-/

@[expose] public section
namespace SFM.Sparse
open Finset Budget BaseField Repair
open scoped Classical
noncomputable section

variable {χ ι : Type*} {E : Finset χ} {he : E.Nonempty} {l : χ → χ → ℝ}
  {x : χ → ℝ} {n k : ℕ} {a ε ζ : ℝ}

def quarter (n k : ℕ) := 2^(n-(k+1))

theorem period_ticks (ζ : ℝ) (hk : k < n) : period ζ n k = 4 * (quarter n k : ℝ) * ζ := by
  rw [period, show n-k = n-(k+1)+1 by omega, span_succ, span, quarter]
  push_cast
  ring

theorem Fold.aligned_phase (f : Fold E he l a ε ζ n x) (hk : k < n) (i : χ) :
    aligned 0 ζ (phase ε ζ n x k i) := by
  have hc : aligned 0 ζ (span ζ (n-k) / 2) := by
    refine ⟨(quarter n k : ℤ),?_⟩
    rw [show n-k = n-(k+1)+1 by omega, span_succ, span, quarter]
    push_cast
    ring
  have hw : aligned 0 ζ (field ε ζ n x k i) := by
    obtain ⟨j,_,ht⟩ := f.lattice hk.le i
    exact ⟨(j:ℤ), by simpa using ht⟩
  unfold phase
  split
  · rw [Pi.neg_apply]
    change aligned 0 ζ (-(field ε ζ n x k i - span ζ (n-k) / 2))
    rw [neg_sub]
    exact hc.minus hw
  · exact hw.minus hc

variable {s : Scale} {r b : ℝ} {lift : ι ↪ χ} {q : ι → ℝ} {d : ℕ}

theorem Tick.cover_size (h : Tick s ζ) (hn : s.n = n) :
    1 ≤ ((n^2:ℕ):ℝ)*ζ := by
  have hsq : s.p 64000000 = s.n^2 := by rw [sq, ← s.unit, s.mul]; rfl
  rw [Nat.cast_pow, ← hn, ← hsq]
  apply le_trans _ (mul_le_mul_of_nonneg_left h.lower (s.nn _))
  rw [s.mul, ← s.pzero]
  exact s.mono (by decide)

theorem Grid.period_le {m : ℕ} (g : Grid s n m r a ε ζ d)
    (ha : 2*a ≤ 1) {j : HeightIndex n}
    (hk : k < count a (BaseField.span ζ d) r j) : period ζ (d+j) k ≤ r := by
  have ha' := (count_active hk).1.2
  have hpow := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (Nat.sub_le (d+j.val) k)
  have hm : BaseField.span ζ (d+j-k) ≤ BaseField.span ζ (d+j) :=
    mul_le_mul_of_nonneg_right hpow g.tick.pos.le
  rw [← g.identity j] at hm
  rw [period]
  linarith only [hm,ha',mul_le_mul_of_nonneg_right ha (g.span.height_pos j).le]

variable [Fintype χ] [Fintype ι] [DecidableEq χ] {y : Data χ n}

def activeSet (E : Finset χ) (lift : ι ↪ χ) :=
  univ.filter fun i => lift i ∉ E

theorem activeSet_size (E : Finset χ) (lift : ι ↪ χ) :
    (activeSet E lift).card ≤ Eᶜ.card := by
  rw [← card_map (f := lift)]
  refine card_le_card ?_
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
  exact mem_compl.mpr (mem_filter.mp hi).2

namespace Series

variable (h : Series s E he l r a ε ζ b d y)
include h

theorem deck (hq : ∀ i, (0 ≤ q i ∧ q i ≤ 1) ∧ aligned 0 ζ (q i))
    (t : FieldIndex n (Fintype.card χ)) :
    Parity.Deck q (angles a ε ζ d y t lift)
      (count a (span ζ d) r t.1) (n^2) (quarter (d+t.1))
      (period ζ (d+t.1)) ζ (activeSet E lift) := by
  constructor
  · intro j hj
    have hk : j < d+t.1.val := by have := (count_active hj).2; omega
    refine ⟨h.grid.tick.pos,period_pos h.grid.tick.pos _ _,period_ticks _ hk,?_,hq,
      fun i => (h.fold t).aligned_phase hk (lift i),fun i => (h.fold t).bound hk.le (lift i)⟩
    apply (h.grid.tick.cover_size h.grid.size).trans
    exact mul_le_mul_of_nonneg_left
      (by linarith only [period_fine h.grid.tick.pos hk,h.grid.tick.pos]) (Nat.cast_nonneg _)
  · intro j hj i hi
    have hk : j < d+t.1.val := by have := (count_active hj).2; omega
    have he' : lift i ∈ E :=
      by_contra fun h' => hi (mem_filter.mpr ⟨mem_univ _,h'⟩)
    exact (h.fold t).fixes hk.le he'

end Series

def precision (n : ℕ) := 2 * levels (n^2)

def tolerance (n : ℕ) : ℝ := 1 / (precision n : ℝ)

theorem precision_pos (n : ℕ) : 0 < precision n := Nat.mul_pos (by decide) (levels_pos _)

theorem tolerance_pos (n : ℕ) : 0 < tolerance n :=
  one_div_pos.mpr (Nat.cast_pos.mpr (precision_pos n))

theorem tolerance_cost (n : ℕ) : (Nat.clog 2 (n^2):ℝ) * tolerance n ≤ 1/2 := by
  have hp : (0 : ℝ) < precision n := Nat.cast_pos.mpr (precision_pos n)
  rw [tolerance, ← mul_div_assoc, div_le_iff₀ hp, precision, levels]
  push_cast
  linarith

theorem Series.plan (h : Series s E he l r a ε ζ b d y)
    (hq : ∀ i, (0 ≤ q i ∧ q i ≤ 1) ∧ aligned 0 ζ (q i))
    (t : FieldIndex n (Fintype.card χ)) :
    Nonempty (Parity.Plan q (angles a ε ζ d y t lift)
      (count a (span ζ d) r t.1) (n^2) (quarter (d+t.1))
      (period ζ (d+t.1)) ζ (activeSet E lift) (tolerance n) (precision n)) := by
  refine (h.deck hq t).plan (precision_pos n) (tolerance_pos n).le ?_
  rw [tolerance, div_mul_cancel₀ _ (Nat.cast_pos.mpr (precision_pos n)).ne']

end
end SFM.Sparse
