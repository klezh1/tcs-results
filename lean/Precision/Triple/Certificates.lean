module

public import Precision.Triple.LP
public import Precision.Triple.Structure
public import Precision.Triple.Weights

/-!
Both sides of the fractional matching LP attain the same value.
The denominator calculation will use the total load on the five
additional vertices, thereby avoiding a sum of rational powers.
-/

@[expose] public section
namespace Precision.Triple
open Finset

variable {h i v k : ℕ}

def matching (h : ℕ) (i : Fin (h+8)) : ℚ := wt h i.val

def cover (h : ℕ) (v : Fin (h+13)) : ℚ := wt h v.val

def value (h : ℕ) : ℚ := ∑ i, matching h i

/-- The load expressed in natural-number coordinates. -/
def mass (h v : ℕ) : ℚ :=
  ∑ i ∈ range (h+8), if v ∈ raw h i then wt h i else 0

theorem load_eq_mass (h : ℕ) (v : Fin (h+13)) :
    load (edge h) (matching h) v = mass h v.val := by
  unfold load mass matching
  simp only [mem_edge]
  exact Fin.sum_univ_eq_sum_range (fun i => if v.val ∈ raw h i then wt h i else 0) _

theorem core_sum (hh : 6 ≤ h) (hv : v < h+8)
    (z : ℕ → ℚ) (ht : ∀ i, h+8 ≤ i → z i = 0) :
    (∑ i ∈ range (h+8), if v ∈ raw h i then z i else 0) = ∑ i ∈ raw h v, z i := by
  calc
    _ = ∑ i ∈ range (h+8), if i ∈ raw h v then z i else 0 := by
      refine sum_congr rfl fun i hi => ?_
      simp only [core_symm hh (mem_range.mp hi) hv]
    _ = ∑ i ∈ raw h v, z i := by
      rw [sum_ite_mem]
      apply sum_subset inter_subset_right
      intro i hi hni
      apply ht
      by_contra! hlt
      exact hni (mem_inter.mpr ⟨mem_range.mpr hlt, hi⟩)

theorem core_mass (hh : 6 ≤ h) (hv : v < h+8) : mass h v = 1 :=
  (core_sum hh hv (wt h) (fun _ hi => wt_tail hi)).trans (raw_price hh hv)

theorem private_mass (hh : 6 ≤ h) (hk : k < 5) :
    mass h (h+8+k) = wt h (privateEdge h k) := by
  calc
    _ = ∑ i ∈ range (h+8), if i = privateEdge h k then wt h i else 0 := by
      refine sum_congr rfl fun i hi => ?_
      simp only [mem_private hh (mem_range.mp hi) hk]
    _ = _ := by
      rw [sum_ite_eq', ite_eq_left (mem_range.mpr (privateEdge_lt _ hk))]

theorem matching_feasible (hh : 6 ≤ h) : Matching (edge h) (matching h) := by
  refine ⟨fun i => wt_nonneg hh i.val, fun v => ?_⟩
  rw [load_eq_mass]
  rcases lt_or_ge v.val (h+8) with hv | hv
  · exact (core_mass hh hv).le
  · obtain ⟨k, hk, eq⟩ : ∃ k < 5, v.val = h+8+k := ⟨v.val-(h+8), by omega, by omega⟩
    rw [eq, private_mass hh hk]
    exact (wt_open hh (privateEdge_lt _ hk)).2.le

theorem cover_feasible (hh : 6 ≤ h) : Cover (edge h) (cover h) :=
  ⟨fun v => wt_nonneg hh v.val, fun i => (edge_price hh i).ge⟩

theorem cover_sum (h : ℕ) : ∑ v, cover h v = value h := by
  unfold value cover matching
  rw [Fin.sum_univ_eq_sum_range (wt h), Fin.sum_univ_eq_sum_range (wt h)]
  symm
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  exact wt_tail (by simpa using hi)

theorem matching_bound (hh : 6 ≤ h) (x : Fin (h+8) → ℚ) (hx : Matching (edge h) x) :
    ∑ i, x i ≤ value h := by
  rw [← cover_sum]
  exact weak_duality hx (cover_feasible hh)

theorem cover_bound (hh : 6 ≤ h) (y : Fin (h+13) → ℚ) (hy : Cover (edge h) y) :
    value h ≤ ∑ v, y v := weak_duality (matching_feasible hh) hy

/-- The three closing leaves together have load one. The two other
leaves have loads 1/3 and the first chain weight. -/
theorem private_mass_sum (hh : 6 ≤ h) :
    ∑ k ∈ range 5, mass h (h+8+k) = 1/3 + X h 0 + 1 := by
  calc
    _ = ∑ k ∈ range 5, wt h (privateEdge h k) :=
      sum_congr rfl fun _ hk => private_mass hh (mem_range.mp hk)
    _ = _ := by
      simp only [sum_range_succ, sum_range_zero]
      change 0 + wt h 2 + wt h 4 + wt h (h+5) + wt h (h+6) + wt h (h+7) = _
      rw [wt_two, wt_X (show 0 < h by omega), wt_Q₁, wt_Q₂, wt_Q₃]
      unfold P
      ring

theorem total_mass (hh : 6 ≤ h) :
    3 * value h = (h : ℚ) + 8 + (1/3 + X h 0 + 1) := by
  have e := load_sum (edge_card hh) (matching h)
  have eh : ∑ v ∈ range (h+8), mass h v = (h : ℚ) + 8 := by
    calc
      _ = ∑ _v ∈ range (h+8), (1 : ℚ) :=
        sum_congr rfl fun _ hv => core_mass hh (mem_range.mp hv)
      _ = _ := by simp
  simp only [load_eq_mass, Nat.cast_ofNat, Fin.sum_univ_eq_sum_range (mass h)] at e
  rw [show h+13 = (h+8)+5 by omega, sum_range_add, eh, private_mass_sum hh] at e
  exact e

theorem value_formula (hh : 6 ≤ h) :
    9 * value h = ((3*h+29 : ℕ) : ℚ) + (-1 : ℚ)^(h+1) / D h := by
  have eq := total_mass hh
  simp only [X, Nat.sub_zero, D_zero, Nat.cast_one, mul_one] at eq
  push_cast
  linarith

end Precision.Triple
