module
public import SFM.SparseBatch
import Mathlib.Data.Fin.Rev

/-!
# Independent phases in a single slot system

Translate the entire field by a scalar. With one common midpoint as
the mask origin, the positive chain sees the selected phase and the
negative chain sees its reverse. Both marginals are uniform, and every
pairwise difference is unchanged. This allows separate stored and
fresh choices while using the ordinary one-origin pilot.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField BaseField.Slots Widths Folds
noncomputable section

variable {α Z : Type} {m N : ℕ} {a δ u : ℝ} {q : α → ℝ} {z : Z → α → ℝ}

def midpoint (a δ u : ℝ) := a + (u+δ)/2

def adjusted (a δ u : ℝ) (j : Fin m) (z : Z → α → ℝ) :=
  fun k i => z k i + (midpoint a δ u - first a δ j)

theorem difference (a δ u : ℝ) (j : Fin m) (z : Z → α → ℝ) (k : Z) (x y : α) :
    adjusted a δ u j z k x - adjusted a δ u j z k y = z k x - z k y :=
  add_sub_add_right_eq_sub _ _ _

theorem reflected_phase (hu : u = (m:ℝ)*δ) (a : ℝ) (j : Fin m) :
    first a δ j + first a δ j.rev = 2*midpoint a δ u := by
  have hh : (j.val : ℝ) + j.rev.val + 1 = m := by
    exact_mod_cast (show j.val + j.rev.val + 1 = m by simp only [Fin.val_rev]; omega)
  rw [first,first,tick,tick,midpoint,hu]
  push_cast
  rw [← hh]
  ring

structure Margin (N : ℕ) (a u : ℝ) (q : α → ℝ) (z : Z → α → ℝ) : Prop where
  range : ∀ i v, a+u ≤ score q z v i ∧ score q z v i ≤ a+(N:ℝ)*u-u

namespace Batch

variable (B : Batch m N a δ u q z)
include B

theorem mid_range : a ≤ midpoint a δ u ∧ midpoint a δ u ≤ a + u := by
  have hm : (1:ℝ) ≤ m := Nat.one_le_cast.mpr B.phases
  have hh := le_mul_of_one_le_left B.tick.le hm
  rw [← B.pitch] at hh
  rw [midpoint]
  constructor <;> linarith only [hh,B.tick]

theorem adjusted_tracks (h : Margin N a u q z) (j : Fin m) :
    Tracks N a (midpoint a δ u) u q (adjusted a δ u j z) := by
  refine ⟨B.positive,B.mid_range.1,B.mid_range.2,?_⟩
  rintro i ⟨k,b⟩
  have hm := B.mid_range
  have hf := first_range B.tick.le B.pitch a j
  have hs := h.range i (k,b)
  cases b <;> simp only [score,ite_true,Bool.false_eq_true,ite_false,
    Pi.add_apply,Pi.sub_apply,adjusted] at hs ⊢ <;>
    constructor <;> linarith only [hm,hf,hs]

end Batch

variable [Fintype α]

theorem adjusted_mask (hu : u = (m:ℝ)*δ) (a : ℝ) (j : Fin m)
    (q : α → ℝ) (z : Z → α → ℝ) (k : Z) (s : Bool) (t : Fin N) :
    masks N (midpoint a δ u) u q (adjusted a δ u j z) ((k,s),t) =
      masks N (first a δ (if s then j else j.rev)) u q z ((k,s),t) := by
  ext i
  cases s <;> simp only [masks,score,ite_true,Bool.false_eq_true,ite_false,mem_upperSet,
    Pi.add_apply,Pi.sub_apply,adjusted] <;>
    constructor <;> intro h <;> linarith only [h,reflected_phase hu a j]

variable [Fintype Z]

def half (N : ℕ) (b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ) (f : Finset α → ℝ)
    (g : α → ℝ) (s : Bool) :=
  ∑ k, ∑ t : Fin N, residual f g (masks N b u q z ((k,s),t))

theorem split_energy (N : ℕ) (b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ)
    (f : Finset α → ℝ) (g : α → ℝ) :
    CountSort.energy (masks N b u q z) f g =
      half N b u q z f g true + half N b u q z f g false := by
  simp only [CountSort.energy,Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib,half]

theorem reflected_mean (hm : 0 < m) (hu : u = (m:ℝ)*δ) (N : ℕ)
    (a : ℝ) (q : α → ℝ) (z : Z → α → ℝ) (f : Finset α → ℝ) (g : α → ℝ) :
    (shifts hm).mean (fun j => u * CountSort.energy
      (masks N (midpoint a δ u) u q (adjusted a δ u j z)) f g) =
    (shifts hm).mean (fun j => u * CountSort.energy (masks N (first a δ j) u q z) f g) := by
  have he (j : Fin m) (s : Bool) :
      half N (midpoint a δ u) u q (adjusted a δ u j z) f g s =
        half N (first a δ (if s then j else j.rev)) u q z f g s := by
    simp only [half,adjusted_mask hu]
  simp only [split_energy,he,ite_true,Bool.false_eq_true,ite_false,mul_add,SlabSlack.Law.mean_add]
  congr 1
  exact Equiv.sum_comp (Fin.revPerm (n := m)) (fun j =>
    (1/(m:ℝ)) * (u * half N (first a δ j) u q z f g false))

end
end SFM.Sparse
