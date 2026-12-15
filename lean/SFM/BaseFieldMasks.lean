module

public import SFM.BaseFieldSlots
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A common shift and the observed slots

Each phase is a residue class of the fine endpoint index. This identifies
the mesh part of a trial's comparison energy with the residual of its
actual finite mask list. The same list gives the count and the complete
signed slot signature used for grouping.
-/

@[expose] public section
namespace SFM.BaseField.Slots
open Finset Folds Widths
noncomputable section

variable {α Z : Type} [Fintype α] [Fintype Z] {a b u δ : ℝ} {m N : ℕ}
  {R : Finset ℝ}

def phase (a δ : ℝ) (hm : 0 < m) (y : ℝ) : Fin m :=
  ⟨(⌊(y-a) / δ⌋₊ - 1) % m, Nat.mod_lt _ hm⟩

theorem phase_eq (hm : 0 < m) (hδ : 0 < δ) (a : ℝ) (i : ℕ) (j : Fin m) :
    phase a δ hm (tick a δ (i*m+j.val+1)) = j := by
  apply Fin.ext
  simp only [phase,tick,add_sub_cancel_left,mul_div_cancel_right₀ _ hδ.ne',
    Nat.floor_natCast,Nat.add_sub_cancel,Nat.mul_comm i m,Nat.mul_add_mod,
    Nat.mod_eq_of_lt j.isLt]

theorem shifted_eq (hm : 0 < m) (hmesh : Mesh R a δ (N*m))
    (hu : u = (m:ℝ) * δ) (f : ℝ → ℝ) (j : Fin m) :
    shifted R a (tick a δ (N*m)) u (phase a δ hm) f j =
      u * ∑ i : Fin N, f (first a δ j + (i.val:ℝ)*u) := by
  let g (y : ℝ) := if j = phase a δ hm y then f y else 0
  have hs : δ * ∑ y ∈ R with a < y ∧ y ≤ tick a δ (N*m), g y =
      sweep R a (tick a δ (N*m)) g := by
    rw [mul_sum, sweep]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨hy',hl,hr⟩ := mem_filter.mp hy
    rw [Repair.mesh_gap hmesh hy' hl hr]
  rw [Repair.mesh_sweep hmesh, Fin.sum_univ_eq_sum_range
    (fun i => δ * g (tick a δ (i+1))), block_sum] at hs
  unfold shifted
  congr 1
  apply mul_left_cancel₀ hmesh.pos.ne'
  refine hs.trans ?_
  rw [mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun i => ∑ k ∈ range m, δ * g (tick a δ (i*m+k+1)))]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun k => δ * g (tick a δ (i.val*m+k+1)))]
  simp only [g, phase_eq hm hmesh.pos, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [first,tick,tick,hu]
  push_cast
  congr 2
  ring

def score (q : α → ℝ) (z : Z → α → ℝ) (v : Z × Bool) :=
  if v.2 then q + z v.1 else q - z v.1

def masks (N : ℕ) (b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ)
    (v : (Z × Bool) × Fin N) :=
  upperSet (score q z v.1) (b + (v.2.val : ℝ) * u)

def signature (N : ℕ) (b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ) (i : α) (v : Z × Bool) :=
  index N b u (score q z v i)

variable [DecidableEq α]

omit [Fintype Z] in
theorem signature_eq (N : ℕ) (b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ)
    (i : α) (v : Z × Bool) :
    signature N b u q z i v =
      (univ.filter fun k : Fin N => i ∈ masks N b u q z (v,k)).card := by
  simp only [signature, index, masks, mem_upperSet]

omit [Fintype Z] in
theorem signature_iff (hu : 0 ≤ u) (N : ℕ) (b : ℝ) (q : α → ℝ)
    (z : Z → α → ℝ) (i j : α) :
    signature N b u q z i = signature N b u q z j ↔
      ∀ w, i ∈ masks N b u q z w ↔ j ∈ masks N b u q z w := by
  constructor
  · rintro he ⟨v,k⟩
    have hh := congrFun he v
    simp only [masks, mem_upperSet, membership hu]
    exact Iff.of_eq (congrArg (k.val < ·) hh)
  · intro hm
    funext v
    rw [signature_eq, signature_eq]
    simp_rw [hm]

theorem count_sum (N : ℕ) (b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ) (i : α) :
    CountSort.count (masks N b u q z) i = ∑ v, signature N b u q z i v := by
  simp only [CountSort.count,card_filter,Fintype.sum_prod_type,signature_eq]

theorem count_eq (N : ℕ) (b u : ℝ) (q : α → ℝ) (z : Z → α → ℝ) (i : α) :
    CountSort.count (masks N b u q z) i =
      ∑ v, (index N b u (q i + z v i) + index N b u (q i - z v i)) := by
  rw [count_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,signature,score,ite_true,Bool.false_eq_true,ite_false,
    Pi.add_apply,Pi.sub_apply]

omit [DecidableEq α] in
theorem mask_energy (hm : 0 < m) (hmesh : Mesh R a δ (N*m))
    (hu : u = (m:ℝ) * δ) (f : Finset α → ℝ) (g q : α → ℝ)
    (z : Z → α → ℝ) (j : Fin m) :
    gridEnergy f g q z R a (tick a δ (N*m)) u (fun _ => phase a δ hm) j =
      u * CountSort.energy (masks N (first a δ j) u q z) f g := by
  rw [gridEnergy, CountSort.energy, Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [shifted_eq hm hmesh hu, Fintype.sum_bool]
  simp only [masks,score,ite_true,Bool.false_eq_true,ite_false,energy,sum_add_distrib]

end
end SFM.BaseField.Slots
