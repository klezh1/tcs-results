module

public import JRP.Upper.Binary

/-!
# Positive emissions lie on one path

Choose the first date at which the doubled prefix reaches the original
row total. Every cell carrying more than half the doubled mass contains
that date. Hence reading just its path preserves all emitted mass.
-/

@[expose] public section

namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type}

theorem emit_heavy {h K d c : ℕ} {x : Table ι} {i : ι}
    (hd : d ≤ h) (he : 0 < emit h K x d c i) : K < mass x (cell h d c) i := by
  by_cases hdh : d < h
  · simp only [emit, ite_eq_left hdh, excess, Pi.add_apply, node, cap] at he
    rw [mass_split hdh]
    omega
  · have hleaf : d = h := by omega
    subst d
    simp [emit, excess] at he
    simpa [cell_leaf, mass] using he

theorem emit_children {h K d c : ℕ} {x : Table ι} {i : ι}
    (hd : d < h) (he : 0 < emit h K x d c i) :
    (∃ t ∈ cell h (d+1) (2*c), 0 < x t i) ∧
      ∃ t ∈ cell h (d+1) (2*c+1), 0 < x t i := by
  simp only [emit, ite_eq_left hd, excess, Pi.add_apply, node, cap] at he
  have support (J : Finset ℕ) (hJ : 0 < mass x J i) : ∃ t ∈ J, 0 < x t i := by
    obtain ⟨t, ht, hne⟩ := exists_ne_zero_of_sum_ne_zero hJ.ne'
    exact ⟨t, ht, Nat.pos_of_ne_zero hne⟩
  exact ⟨support _ (by omega), support _ (by omega)⟩

private theorem total_twice (T : ℕ) (x : Table ι) (i : ι) :
    total T (times 2 x) i = 2 * total T x i := by
  simp only [total, mass, times, scale, mul_sum]

private theorem median {T K : ℕ} {x : Table ι} {i : ι}
    (hK : 0 < K) (hx : total T x i = K) :
    ∃ t < T, 0 < x t i ∧ total t (times 2 x) i < K ∧ K ≤ total (t+1) (times 2 x) i := by
  have hT : K ≤ total T (times 2 x) i := by rw [total_twice, hx]; omega
  have hex : ∃ n, K ≤ total n (times 2 x) i := ⟨T, hT⟩
  have hbound := Nat.find_min' hex hT
  have hafter := Nat.find_spec hex
  cases hn : Nat.find hex with
  | zero =>
    rw [hn] at hafter
    simp [total, mass] at hafter
    omega
  | succ t =>
    rw [hn] at hafter hbound
    have hbefore : total t (times 2 x) i < K :=
      lt_of_not_ge (Nat.find_min hex (by omega))
    have hstep : total (t+1) (times 2 x) i = total t (times 2 x) i + 2 * x t i :=
      sum_range_succ _ _
    exact ⟨t, hbound, by omega, hbefore, hafter⟩

private theorem heavy_contains {h K d c t : ℕ} {x : Table ι} {i : ι}
    (hd : d ≤ h) (hc : c < 2^d) (ht : t < 2^h)
    (hbefore : total t x i < K) (hafter : K ≤ total (t+1) x i)
    (hall : total (2^h) x i = 2*K) (hm : K < mass x (cell h d c) i) :
    idx h d t = c := by
  apply idx_eq
  apply cell_mem.mpr
  constructor
  · -- A cell strictly to the right would be disjoint from a prefix of mass at least K.
    by_contra! hleft
    have hdis : Disjoint (range (t+1)) (cell h d c) := by
      apply disjoint_left.mpr
      intro u hu hj
      have hur := mem_range.mp hu
      have hlu := (cell_mem.mp hj).1
      omega
    have hs : range (t+1) ∪ cell h d c ⊆ range (2^h) :=
      union_subset (range_mono ht) (cell_sub hd hc)
    have hsum : total (t+1) x i + mass x (cell h d c) i ≤ total (2^h) x i := by
      unfold total mass
      rw [← sum_union hdis]
      exact sum_le_sum_of_subset hs
    omega
  · -- A cell strictly to the left lies in a prefix of mass less than K.
    by_contra! hright
    have hs : cell h d c ⊆ range t := fun _ hu =>
      mem_range.mpr ((cell_mem.mp hu).2.trans_lt hright)
    have hsum : mass x (cell h d c) i ≤ total t x i := sum_le_sum_of_subset hs
    omega

theorem choose_paths {h K : ℕ} {x : Table ι} {A : Finset ι} (hK : 0 < K)
    (hx : ∀ i ∈ A, total (2^h) x i = K) :
    ∃ m : ι → ℕ, ∀ i ∈ A, OnPath h K x m i := by
  let m : ι → ℕ := fun i =>
    if hi : i ∈ A then Classical.choose (median hK (hx i hi)) else 0
  refine ⟨m, ?_⟩
  intro i hi
  obtain ⟨ht, hpos, hbefore, hafter⟩ := Classical.choose_spec (median hK (hx i hi))
  unfold OnPath
  simp only [m, dite_eq_left hi]
  refine ⟨ht, hpos, ?_⟩
  intro d c hd hc he
  exact heavy_contains hd hc ht hbefore hafter
    (by rw [total_twice, hx i hi]) (emit_heavy hd he)

theorem trace_total {h K : ℕ} {x : Table ι} {m : ι → ℕ} {i : ι}
    (hp : OnPath h K x m i) (hx : total (2^h) x i = K) :
    total (h+1) (traced h K x m) i = K := by
  calc
    _ = ∑ d ∈ range (h+1), ∑ c ∈ range (2^d), emit h K (times 2 x) d c i := by
      unfold total mass
      apply sum_congr rfl
      intro d hd
      have hdh : d ≤ h := Nat.le_of_lt_succ (mem_range.mp hd)
      rw [sum_eq_single_of_mem (idx h d (m i)) (mem_range.mpr (idx_lt hdh hp.1))]
      · rfl
      intro c hc hne
      exact Nat.eq_zero_of_not_pos fun he => hne (hp.2.2 d c hdh (mem_range.mp hc) he).symm
    _ = total (2^h) (times 2 x) i - K := tree_mass _ _ _ _
    _ = K := by rw [total_twice, hx]; omega

end
end JRP.Upper
