module

public import JRP.Upper.Defs

/-!
Threshold identities for the integer Lovász extension. We may sum to
any common upper bound because all higher layers are empty.
-/

@[expose] public section

namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι]

theorem mem_layer {u : Vec ι} {i : ι} {j : ℕ} :
    i ∈ layer u j ↔ j < u i := by simp [layer]

theorem le_height (u : Vec ι) (i : ι) : u i ≤ height u :=
  le_sup (f := u) (mem_univ i)

theorem layer_mono {u v : Vec ι} (h : ∀ i, u i ≤ v i) (j : ℕ) :
    layer u j ⊆ layer v j :=
  fun i hi => mem_layer.mpr ((mem_layer.mp hi).trans_le (h i))

variable [DecidableEq ι]

theorem lov_range {f : Rate ι} (hf : OK f) {u : Vec ι} {n : ℕ} (hu : ∀ i, u i ≤ n) :
    lov f u = ∑ j ∈ range n, f (layer u j) := by
  have hn : height u ≤ n := Finset.sup_le (fun i _ => hu i)
  apply sum_subset (range_mono hn)
  intro j _ hj
  have he : layer u j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact hj (mem_range.mpr ((mem_layer.mp hi).trans_le (le_height u i)))
  rw [he, hf.nil]

theorem lov_zero {f : Rate ι} (hf : OK f) : lov f 0 = 0 := by
  rw [lov_range hf (u := 0) (n := 0) (fun _ => le_rfl), range_zero, sum_empty]

theorem lov_mono {f : Rate ι} (hf : OK f) {u v : Vec ι} (h : ∀ i, u i ≤ v i) :
    lov f u ≤ lov f v := by
  rw [lov_range hf (fun i => (h i).trans (le_height v i))]
  exact sum_le_sum fun j _ => hf.mono (layer_mono h j)

private theorem cap_sum {f : Rate ι} (hf : OK f) (K : ℕ) (u : Vec ι) :
    lov f (cap K u) = ∑ j ∈ range K, f (layer u j) := by
  have hcap (i : ι) : cap K u i ≤ K := min_le_left _ _
  rw [lov_range hf hcap]
  refine sum_congr rfl fun j hj => congrArg f ?_
  ext i
  simp only [mem_layer, cap, Nat.lt_min, mem_range.mp hj, true_and]

/-- Capping takes the first `K` thresholds. Excess shifts the others down by `K`. -/
theorem lov_split {f : Rate ι} (hf : OK f) (K : ℕ) (u : Vec ι) :
    lov f (cap K u) + lov f (excess K u) = lov f u := by
  have he (i : ι) : excess K u i ≤ height u := (Nat.sub_le _ _).trans (le_height u i)
  have hu (i : ι) : u i ≤ K + height u := (le_height u i).trans (Nat.le_add_left _ _)
  rw [cap_sum hf, lov_range hf he, lov_range hf hu, sum_range_add]
  congr 1
  refine sum_congr rfl fun j _ => congrArg f ?_
  ext i
  rw [mem_layer, mem_layer, excess, Nat.lt_sub_iff_add_lt, Nat.add_comm j K]

theorem lov_dominates {f : Rate ι} (hf : OK f) {K : ℕ} {u : Vec ι} {S : Finset ι}
    (h : ∀ i ∈ S, K ≤ u i) : K * f S ≤ lov f u := by
  calc
    _ = ∑ _j ∈ range K, f S := by rw [sum_const, card_range, Nat.nsmul_eq_mul]
    _ ≤ ∑ j ∈ range K, f (layer u j) := by
      refine sum_le_sum fun j hj => hf.mono ?_
      exact fun i hi => mem_layer.mpr ((mem_range.mp hj).trans_le (h i hi))
    _ = lov f (cap K u) := (cap_sum hf K u).symm
    _ ≤ lov f u := lov_mono hf (fun _ => min_le_right _ _)

theorem lov_inc {g : Series ι} (hg : Chrono g) {s t : ℕ} (hst : s ≤ t)
    {u v : Vec ι} (h : ∀ i, u i ≤ v i) :
    lov (g s) v + lov (g t) u ≤ lov (g s) u + lov (g t) v := by
  have hu (i : ι) : u i ≤ height v := (h i).trans (le_height v i)
  rw [lov_range (hg.ok t) hu, lov_range (hg.ok s) hu]
  unfold lov
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun j _ => hg.inc hst (layer_mono h j)

theorem lov_earlier {g : Series ι} (hg : Chrono g) {s t : ℕ} (hst : s ≤ t) (u : Vec ι) :
    lov (g s) u ≤ lov (g t) u := by
  have h := lov_inc hg hst (u := 0) (v := u) (fun _ => Nat.zero_le _)
  rwa [lov_zero (hg.ok t), lov_zero (hg.ok s), Nat.add_zero, Nat.zero_add] at h

/-- Scaling repeats each threshold layer on a block of `k` consecutive indices. -/
theorem lov_scale {f : Rate ι} (hf : OK f) (k : ℕ) (u : Vec ι) :
    lov f (scale k u) = k * lov f u := by
  have hbound (i : ι) : scale k u i ≤ k * height u := Nat.mul_le_mul_left k (le_height u i)
  rw [lov_range hf hbound, lov]
  generalize height u = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, Nat.mul_add, ih]
    congr 1
    calc
      _ = ∑ _j ∈ range k, f (layer u n) := by
        refine sum_congr rfl fun j hj => congrArg f ?_
        ext i
        rw [mem_layer, mem_layer, scale]
        constructor
        · intro h
          by_contra! hle
          have := Nat.mul_le_mul_left k hle
          omega
        · intro h
          have hmul := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
          rw [Nat.mul_succ] at hmul
          exact (Nat.add_lt_add_left (mem_range.mp hj) _).trans_le hmul
      _ = _ := by rw [sum_const, card_range, Nat.nsmul_eq_mul]

end
end JRP.Upper
