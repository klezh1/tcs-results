module

public import JRP.Upper.Subadd
public import JRP.Upper.Dyadic

/-!
Mass and price on a complete binary tree. Each internal node combines
its children's capped vectors and emits the excess at the start of the
right child. A leaf emits the excess of its original column.
-/

@[expose] public section

namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type}

/-- Regroup a level as pairs of children in calendar order. -/
theorem sum_pair (d : ℕ) (f : ℕ → ℕ) :
    (∑ c ∈ range (2^(d+1)), f c) = ∑ c ∈ range (2^d), (f (2*c) + f (2*c+1)) := by
  have aux (n : ℕ) :
      (∑ c ∈ range (2*n), f c) = ∑ c ∈ range n, (f (2*c) + f (2*c+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]
  rw [Nat.pow_succ', aux]

theorem mass_split {h d : ℕ} (hd : d < h) (c : ℕ) (x : Table ι) (i : ι) :
    mass x (cell h d c) i =
      mass x (cell h (d+1) (2*c)) i + mass x (cell h (d+1) (2*c+1)) i := by
  unfold mass
  rw [cell_union hd c, sum_union (cell_disjoint h d c)]

private theorem node_split {h d : ℕ} (hd : d < h) (K c : ℕ) (x : Table ι) :
    node h K x d c =
      cap K (node h K x (d+1) (2*c) + node h K x (d+1) (2*c+1)) := by
  funext i
  simp only [node, cap, Pi.add_apply, mass_split hd c x i]
  omega

private theorem node_leaf (h K c : ℕ) (x : Table ι) : node h K x h c = cap K (x c) := by
  funext i
  simp only [node, cap, mass, cell_leaf, sum_singleton]

private def incoming (h : ℕ) (C : ℕ → ℕ → ℕ) (L : ℕ → ℕ) (d c : ℕ) : ℕ :=
  if d < h then C (d+1) (2*c) + C (d+1) (2*c+1) else L c

/-- Each cap except the root appears exactly once at its parent. The
leaves receive the original columns, contributing the separate sum of L. -/
private theorem incoming_sum (h : ℕ) (C : ℕ → ℕ → ℕ) (L : ℕ → ℕ) :
    (∑ d ∈ range (h+1), ∑ c ∈ range (2^d), incoming h C L d c) + C 0 0 =
      (∑ d ∈ range (h+1), ∑ c ∈ range (2^d), C d c) + ∑ c ∈ range (2^h), L c := by
  have step (d : ℕ) (hd : d ∈ range h) :
      (∑ c ∈ range (2^d), incoming h C L d c) = ∑ c ∈ range (2^(d+1)), C (d+1) c := by
    rw [sum_pair]
    simp only [incoming, ite_eq_left (mem_range.mp hd)]
  rw [sum_range_succ, sum_congr rfl step, Nat.add_right_comm,
    sum_range_succ' (fun d => ∑ c ∈ range (2^d), C d c) h]
  simp [incoming]

/-- The total emission of a row equals its mass above the root cap. -/
theorem tree_mass (h K : ℕ) (x : Table ι) (i : ι) :
    (∑ d ∈ range (h+1), ∑ c ∈ range (2^d), emit h K x d c i) =
      total (2^h) x i - K := by
  let C := fun d c => node h K x d c i
  let L := fun c => x c i
  have step (d : ℕ) (hd : d ≤ h) (c : ℕ) :
      C d c + emit h K x d c i = incoming h C L d c := by
    rcases lt_or_eq_of_le hd with hlt | rfl
    · simp only [C, incoming, emit, ite_eq_left hlt, node_split hlt, cap, excess, Pi.add_apply]
      omega
    · simp only [C, L, incoming, emit, lt_self_iff_false, ite_false, node_leaf, cap, excess]
      omega
  have hall := sum_congr (s₁ := range (h+1)) rfl fun d hd =>
    sum_congr (s₁ := range (2^d)) rfl fun c _ =>
      step d (Nat.le_of_lt_succ (mem_range.mp hd)) c
  simp only [sum_add_distrib] at hall
  have hroot : C 0 0 = min K (∑ c ∈ range (2^h), L c) := by
    simp only [C, L, node, cap, cell_root, mass]
  have hsum := incoming_sum h C L
  rw [← hall, hroot] at hsum
  change _ = (∑ c ∈ range (2^h), L c) - K
  omega

/-- The sum of all emitted prices is bounded by the original fractional price. -/
theorem tree_price [Fintype ι] [DecidableEq ι] {g : Series ι} (hg : Chrono g)
    (h K : ℕ) (x : Table ι) :
    (∑ d ∈ range (h+1), ∑ c ∈ range (2^d), lov (g (site h d c)) (emit h K x d c)) ≤
      frac (2^h) g x := by
  let C := fun d c => lov (g (left h d c)) (node h K x d c)
  let L := fun c => lov (g c) (x c)
  have step (d : ℕ) (hd : d ≤ h) (c : ℕ) :
      C d c + lov (g (site h d c)) (emit h K x d c) ≤ incoming h C L d c := by
    rcases lt_or_eq_of_le hd with hlt | rfl
    · simp only [C, incoming, site, emit, ite_eq_left hlt, left_child hlt, node_split hlt]
      exact cap_pair hg (cut_ge hlt c) (fun _ => min_le_left _ _) _
    · simp only [C, L, incoming, site, emit, lt_self_iff_false, ite_false, left_leaf, node_leaf]
      exact (lov_split (hg.ok c) K (x c)).le
  have hall := sum_le_sum (s := range (h+1)) fun d hd =>
    sum_le_sum (s := range (2^d)) fun c _ =>
      step d (Nat.le_of_lt_succ (mem_range.mp hd)) c
  simp only [sum_add_distrib] at hall
  have hsum := incoming_sum h C L
  change _ ≤ ∑ c ∈ range (2^h), L c
  omega

end
end JRP.Upper
