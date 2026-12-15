module
public import SFM.SparseLocal
import Mathlib.Tactic.Positivity

/-!
# Two parity classes per fold

The origin is one period below zero. Thus a window spanning negative
perturbed scores is included. We use two families of m+1 windows each,
with disjoint enlargements within each family. The strip count for the
occupied windows is charged only to supported labels.
-/

@[expose] public section
namespace SFM.Sparse.Parity
open Finset
noncomputable section

variable {m : ℕ} {R y : ℝ}

def index (p : Fin 2) (j : Fin (m+1)) := 2*j.val + p.val

def hi (R : ℝ) (p : Fin 2) (j : Fin (m+1)) := (index p j : ℝ) * R

def lo (R : ℝ) (p : Fin 2) (j : Fin (m+1)) := hi R p j - R

theorem index_le (p : Fin 2) (j : Fin (m+1)) : index p j ≤ 2*m+1 := by
  unfold index
  omega

theorem unique_window (hp : 0 < R) (hl : -R < y) (hu : y ≤ ((2*m+1:ℕ):ℝ)*R) :
    ∃! v : Fin 2 × Fin (m+1), lo R v.1 v.2 < y ∧ y ≤ hi R v.1 v.2 := by
  have hex : ∃ i : ℕ, y ≤ (i:ℝ)*R := ⟨_,hu⟩
  let i := Nat.find hex
  have hil : i ≤ 2*m+1 := Nat.find_min' hex hu
  have hi' : y ≤ (i:ℝ)*R := Nat.find_spec hex
  have hl' : (i:ℝ)*R-R < y := by
    cases he : i with
    | zero => simpa using hl
    | succ j =>
      have hprev := lt_of_not_ge (Nat.find_min hex (show j < i by omega))
      rw [Nat.cast_succ, add_mul, one_mul, add_sub_cancel_right]
      exact hprev
  let p : Fin 2 := ⟨i%2,by omega⟩
  let j : Fin (m+1) := ⟨i/2, by omega⟩
  have hid : index p j = i := by unfold index p j; dsimp; omega
  refine ⟨(p,j), ?_, ?_⟩
  · change lo R p j < y ∧ y ≤ hi R p j
    rw [lo, hi, hid]
    exact ⟨hl',hi'⟩
  · rintro ⟨p',j'⟩ ⟨hu',hv'⟩
    have hmin : i ≤ index p' j' := Nat.find_min' hex hv'
    have hmax : index p' j' ≤ i := by
      by_contra! h
      have hh := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (show i+1 ≤ index p' j' from h) :
          ((i+1:ℕ):ℝ) ≤ index p' j') hp.le
      rw [Nat.cast_add, Nat.cast_one] at hh
      change (index p' j' : ℝ)*R-R < y at hu'
      linarith only [hh,hi',hu']
    unfold index at hmin hmax hid
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

theorem width (R : ℝ) (p : Fin 2) (j : Fin (m+1)) : hi R p j - lo R p j = R := by
  unfold lo
  ring

theorem separated (hp : 0 < R) (p : Fin 2) {i j : Fin (m+1)} (h : i < j) :
    hi R p i + R/4 ≤ lo R p j - R/4 := by
  have h1 : index p i + 2 ≤ index p j := by unfold index; omega
  have h2 : (index p i : ℝ) + 2 ≤ (index p j : ℝ) := by exact_mod_cast h1
  unfold lo hi
  linarith only [mul_le_mul_of_nonneg_right h2 hp.le, hp]

variable {ι : Type*} {D : Finset ι} {q : ι → ℝ}

def localSet (D : Finset ι) (q : ι → ℝ) (R : ℝ) (p : Fin 2) (j : Fin (m+1)) :=
  hit D q (R/4) (lo R p j) (hi R p j)

theorem disjoint (hp : 0 < R) (p : Fin 2) {i j : Fin (m+1)} (h : i ≠ j) :
    Disjoint (localSet D q R p i) (localSet D q R p j) := by
  refine disjoint_left.mpr ?_
  intro z hi hj
  have h1 := (mem_filter.mp hi).2
  have h2 := (mem_filter.mp hj).2
  rcases lt_or_gt_of_ne h with h | h
  · exact h1.2.not_ge ((separated hp p h).trans h2.1)
  · exact h2.2.not_ge ((separated hp p h).trans h1.1)

theorem total (hp : 0 < R) (p : Fin 2) (V : Finset (Fin (m+1))) :
    ∑ j ∈ V, (localSet D q R p j).card ≤ D.card := by
  classical
  rw [← card_biUnion (fun _ _ _ _ h => disjoint hp p h)]
  refine card_le_card ?_
  intro i hi
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hi
  exact (mem_filter.mp hj).1

def occupied (D : Finset ι) (q : ι → ℝ) (R : ℝ) (m : ℕ) (p : Fin 2) :=
  univ.filter fun j : Fin (m+1) => (localSet D q R p j).Nonempty

theorem strip_count (hp : 0 < R) (p : Fin 2)
    {S : Fin (m+1) → List (ℝ × ℝ)} {B : ℕ}
    (hc : ∀ j, (S j).length ≤ (2 * (localSet D q R p j).card + 2) * B) :
    ∑ j ∈ occupied D q R m p, (S j).length ≤ 4 * D.card * B := by
  let V := occupied D q R m p
  have hb (j : Fin (m+1)) (hj : j ∈ V) :
      (S j).length ≤ 4 * (localSet D q R p j).card * B := by
    have hh := card_pos.mpr (mem_filter.mp hj).2
    exact (hc j).trans (Nat.mul_le_mul_right _ (by omega))
  refine (sum_le_sum hb).trans ?_
  rw [← sum_mul, ← mul_sum]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (total hp p V))

end
end SFM.Sparse.Parity
