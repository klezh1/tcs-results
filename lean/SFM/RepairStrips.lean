module

public import SFM.RepairProfile
public import SFM.FiniteMenuStock
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Lattice measurements for sparse windows

All geometrical choices, the sparse strip list, and the finite menu are
chosen before the oracle input. For every input the same measurements
compute the two-threshold statistic and sample strips at their true
length times gap, with a null answer on zero total mass.
-/

@[expose] public section
namespace SFM.Repair

open Finset Kernels FiniteMenu Folds Widths
open scoped Classical
noncomputable section

variable {Q α ι : Type} {R : Finset ℝ} {a b d l r c ε ζ : ℝ} {n k : ℕ}
  {q φ : α → ℝ} {S : List (ℝ × ℝ)}

private theorem strips_mem (h : Strips R a d ε l r S) {z : ℝ × ℝ} (hz : z ∈ S) :
    z.1 ∈ R ∧ z.2 ∈ R ∧ l ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ r := by
  induction h with
  | nil => simp at hz
  | cons h t ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨h.left, h.right, le_rfl, h.lt, t.le⟩
    · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih hz
      exact ⟨h₁, h₂, h.lt.le.trans h₃, h₄, h₅⟩

theorem window_mem (h : Window R q φ c ε a d S) {z : ℝ × ℝ} (hz : z ∈ S) :
    z.1 ∈ R ∧ z.2 ∈ R ∧ a ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ d := by
  induction h with
  | run _ hs => exact strips_mem hs hz
  | join u v ih₁ ih₂ =>
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih₁ hz
      exact ⟨h₁, h₂, h₃, h₄, h₅.trans v.le⟩
    · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih₂ hz
      exact ⟨h₁, h₂, u.le.trans h₃, h₄, h₅⟩

private theorem on_mesh (hm : Mesh R a ζ n) {x : ℝ} (hx : x ∈ R)
    (hl : a ≤ x) (hr : x ≤ tick a ζ n) : ∃ i ≤ n, tick a ζ i = x := by
  rcases hl.eq_or_lt with e | h
  · exact ⟨0, Nat.zero_le _, (tick_zero _ _).trans e⟩
  rcases hr.eq_or_lt with e | h'
  · exact ⟨n, le_rfl, e.symm⟩
  rw [← tick_zero a ζ] at h
  obtain ⟨i, _, hi, he⟩ := hm.index le_rfl hx h h'
  exact ⟨i, hi.le, he⟩

theorem strip_ticks (hm : Mesh R a ζ n) (h : Window R q φ c ε a (tick a ζ n) S) :
    ∃ t : Fin S.length → Fin (n+1), ∀ i,
      ((t i).val : ℝ) * ζ = (S.get i).2 - (S.get i).1 ∧ 0 < (t i).val := by
  have hx (i : Fin S.length) : ∃ j : Fin (n+1),
      (j.val : ℝ) * ζ = (S.get i).2 - (S.get i).1 ∧ 0 < j.val := by
    obtain ⟨hu, hv, hl, hm', hr⟩ := window_mem h (List.get_mem S i)
    obtain ⟨u, _, eu⟩ := on_mesh hm hu hl (hm'.le.trans hr)
    obtain ⟨v, hv', ev⟩ := on_mesh hm hv (hl.trans hm'.le) hr
    have huv : u < v := (tick_increasing a hm.pos).lt_iff_lt.mp (eu ▸ ev ▸ hm')
    refine ⟨⟨v-u, by omega⟩, ?_, Nat.sub_pos_of_lt huv⟩
    dsimp only
    rw [Nat.cast_sub huv.le, ← eu, ← ev, tick, tick]
    ring
  exact Classical.axiomOfChoice hx

/-- All possible measured weights on a fixed table, with widths ≤ K
ticks and a list of length ≤ N. -/
def profileStock (Q : Type) [Fintype Q] (K N : ℕ) : Finset (Form Q) :=
  totals (listForms (fun z : Q × Q × Q × Q × Fin (K+1) =>
    ((entry z.1).combine (entry z.2.1) 1 1).combine
      ((entry z.2.2.1).combine (entry z.2.2.2.1) 1 1)
      (z.2.2.2.2.val : ℚ) (- (z.2.2.2.2.val : ℚ)))) N

theorem profile_mem [Fintype Q] [DecidableEq α] [Fintype ι] (proj : Finset α → Q)
    (A B : ι → Finset α) (w : ι → ℕ) {K N : ℕ} (hw : ∀ i, w i ≤ K)
    (hN : Fintype.card ι ≤ N) : masses (weights proj A B w) ⊆ profileStock Q K N := by
  apply masses_subset _ hN
  intro i
  exact mem_listForms _ (proj (A i), proj (B i), proj (A i ∩ B i), proj (A i ∪ B i),
    (⟨w i, Nat.lt_succ_of_le (hw i)⟩ : Fin (K+1)))

theorem tally_eq_sum (S : List (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) :
    tally S f = ∑ i : Fin S.length, ((S.get i).2 - (S.get i).1) *
      f (S.get i).1 (S.get i).2 := by
  let g := fun p : ℝ × ℝ => (p.2 - p.1) * f p.1 p.2
  have hh : (S.map g).sum = ∑ i, (g ∘ S.get) i := by
    rw [← Fin.sum_ofFn, ← List.map_ofFn, List.ofFn_get]
  exact hh

variable [Fintype α] [DecidableEq α]

def leftMask (q φ : α → ℝ) (S : List (ℝ × ℝ)) (i : Fin S.length) :=
  upperSet (q + φ) (S.get i).2

def rightMask (q φ : α → ℝ) (S : List (ℝ × ℝ)) (i : Fin S.length) :=
  above (q - φ) (S.get i).1

def stripForm (proj : Finset α → Q) (q φ : α → ℝ) (S : List (ℝ × ℝ))
    (t : Fin S.length → Fin (n+1)) :=
  weights proj (leftMask q φ S) (rightMask q φ S) (fun i => (t i).val)

theorem stripForm_eval [Fintype Q] (proj : Finset α → Q)
    (q φ : α → ℝ) (S : List (ℝ × ℝ)) (t : Fin S.length → Fin (n+1))
    (ht : ∀ i, ((t i).val : ℝ) * ζ = (S.get i).2 - (S.get i).1)
    (w : Q → ℝ) (off : ℝ) :
    (∑ i, (stripForm proj q φ S t i).eval w) * ζ =
      tally S (measured (fun A => w (proj A) - off) q φ) := by
  rw [sum_mul, tally_eq_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [stripForm, weights, mixed_eval _ _ _ _ _ off, mul_right_comm, ht]
  rfl

end
end SFM.Repair
