module

public import SFM.MeasuredSampleCorners

/-!
# A mixed cell as a finite-menu experiment

The sampler below is a policy on the original paid sign replies. For each
list split it reads four entries and issues a ratio signal on the paid
addresses. The output distribution is the same as the real-reply sampler
of SampleGrid, for every statistic on the selected pair and for every
initial history. The case of vanishing total mass is included.
-/

@[expose] public section
namespace SFM.MeasuredSample

open Finset Kernels Interleave FiniteMenu.Simulation
open scoped Classical
noncomputable section

variable {α ι : Type} [DecidableEq α]
    {h : List (Finset α)} {P U V : Finset α} {u v : List ι}
    (A : ι → Finset α)

theorem afterColumns (p : Paid h P U (cover A v)) (k : ℕ) :
    Paid (post h P U (cover A (v.take k))) (P ∪ cover A (v.take k)) U
      (cover A (v.drop k)) := by
  have hp := p.post P U (cover A (v.take k))
  have hv : cover A v = cover A (v.take k) ∪ cover A (v.drop k) := by
    rw [← cover_append, List.take_append_drop]
  rw [hv] at hp
  exact hp.columns (post_paid _ _ _ _)

theorem afterRows (p : Paid h P (cover A u) V) (k : ℕ) :
    Paid (post h P (cover A (u.take k)) V) (P ∪ cover A (u.take k))
      (cover A (u.drop k)) V := by
  have hp := p.post P (cover A (u.take k)) V
  have hu : cover A u = cover A (u.take k) ∪ cover A (u.drop k) := by
    rw [← cover_append, List.take_append_drop]
  rw [hu] at hp
  exact hp.rows (post_paid _ _ _ _)

def endpoint : List ι → List ι → Option (ι × ι)
  | i :: _, j :: _ => some (i, j)
  | _, _ => none

variable [Fintype α] {F : Finset (Form (Finset α))}
    (hF : rectForms α ⊆ F)

abbrev CellTree (F : Finset (Form (Finset α))) (ι : Type) :=
  Tree (FiniteMenu.menu F) (Option (ι × ι))

/-- Bisect the second list, moving its earlier part into the prefix
whenever the ratio bit selects the later part. -/
def columns (P : Finset α) (u v : List ι) : (e : ℕ) → {h : List (Finset α)} →
    Paid h P (cover A u) (cover A v) → CellTree F ι h (4 * e) e
  | 0, _, _ => .output (endpoint u v)
  | e + 1, h, p =>
    let a := v.take (2 ^ e)
    let b := v.drop (2 ^ e)
    split hF p (cover A u) (cover A a)
      (columns P u a e (post_paid h P (cover A u) (cover A a)))
      (columns (P ∪ cover A a) u b e (afterColumns A p (2 ^ e)))

/-- Bisect the first list before starting the second. -/
def rows (P : Finset α) (u v : List ι) (e : ℕ) : (d : ℕ) → {h : List (Finset α)} →
    Paid h P (cover A u) (cover A v) → CellTree F ι h (4 * (e + d)) (e + d)
  | 0, _, p => columns A hF P u v e p
  | d + 1, h, p =>
    let a := u.take (2 ^ d)
    let b := u.drop (2 ^ d)
    split hF p (cover A a) (cover A v)
      (rows P a v e d (post_paid h P (cover A a) (cover A v)))
      (rows (P ∪ cover A a) b v e d (afterRows A p (2 ^ d)))

variable {f : Finset α → ℝ} (g : Option (ι × ι) → ℝ)

theorem columns_law (hf : IsSubmodular f) (P : Finset α) {u v : List ι} {e : ℕ}
    (hu : u.length ≤ 1) (hv : v.length ≤ 2 ^ e)
    (hd : Disjoint (cover A u) (cover A v)) (p : Paid h P (cover A u) (cover A v)) :
    mass f P (cover A u) (cover A v) *
        payoff (FiniteMenu.menu F) f g (columns A hF P u v e p) =
      grid A (SampleGrid.testedCell A g f) P u v := by
  induction e generalizing P v h with
  | zero =>
    rw [columns, payoff]
    have hleaf : g (endpoint u v) =
        SampleGrid.Program.mean f g (SampleGrid.leaf (α := α) u v) := by
      cases u <;> cases v <;> rfl
    rw [hleaf]
    exact SampleGrid.leaf_law A g f P hu (by simpa using hv)
  | succ e ih =>
    let a := v.take (2 ^ e)
    let b := v.drop (2 ^ e)
    have he : a ++ b = v := List.take_append_drop _ _
    obtain ⟨ha, hb⟩ := SampleGrid.split_lengths hv
    rw [← he, cover_append, disjoint_union_right] at hd
    have hm : mass f P (cover A u) (cover A v) =
        mass f P (cover A u) (cover A a) + mass f (P ∪ cover A a) (cover A u) (cover A b) := by
      rw [← he, cover_append, mass_union_right]
    rw [columns, payoff_split hF p f g _ _ _ _ (mass_nonneg hf P hd.1) (mass_nonneg hf _ hd.2) hm,
      ih P ha hd.1, ih _ hb hd.2]
    exact (grid_append_right A _ P u a b).symm.trans (by rw [he])

theorem rows_law (hf : IsSubmodular f) (P : Finset α) {u v : List ι} {d e : ℕ}
    (hu : u.length ≤ 2 ^ d) (hv : v.length ≤ 2 ^ e)
    (hd : Disjoint (cover A u) (cover A v)) (p : Paid h P (cover A u) (cover A v)) :
    mass f P (cover A u) (cover A v) *
        payoff (FiniteMenu.menu F) f g (rows A hF P u v e d p) =
      grid A (SampleGrid.testedCell A g f) P u v := by
  induction d generalizing P u h with
  | zero =>
    rw [rows]
    exact columns_law A hF g hf P (by simpa using hu) hv hd p
  | succ d ih =>
    let a := u.take (2 ^ d)
    let b := u.drop (2 ^ d)
    have he : a ++ b = u := List.take_append_drop _ _
    obtain ⟨ha, hb⟩ := SampleGrid.split_lengths hu
    rw [← he, cover_append, disjoint_union_left] at hd
    have hm : mass f P (cover A u) (cover A v) =
        mass f P (cover A a) (cover A v) + mass f (P ∪ cover A a) (cover A b) (cover A v) := by
      rw [← he, cover_append, mass_union_left]
    rw [rows, payoff_split hF p f g _ _ _ _ (mass_nonneg hf P hd.1) (mass_nonneg hf _ hd.2) hm,
      ih P ha hd.1, ih _ hb hd.2]
    exact (grid_append_left A _ P a b v).symm.trans (by rw [he])

/-- The initial four queries expose the sign of the total mass. The initial
address list is arbitrary and may already include some of the corners. -/
def sample (P : Finset α) (u v : List ι) (h : List (Finset α)) :
    CellTree F ι h (4 * SampleGrid.depth u v + 4) (SampleGrid.depth u v) :=
  read F h P (cover A u) (cover A v) fun r =>
    if (r ⟨_, rect_mem hF P (cover A u) (cover A v)⟩).2 then .output none
    else widen (rows A hF P u v (Nat.clog 2 v.length) (Nat.clog 2 u.length)
      (post_paid h P (cover A u) (cover A v)))
      (by unfold SampleGrid.depth; omega) (by unfold SampleGrid.depth; omega)

/-- The exact output expectation of the paid-sign and ratio-bit policy. -/
theorem sample_law (hf : IsSubmodular f) (P : Finset α) {u v : List ι}
    (hd : Disjoint (cover A u) (cover A v)) (h : List (Finset α)) :
    let m := mass f P (cover A u) (cover A v)
    payoff (FiniteMenu.menu F) f g (sample A hF P u v h) =
      if 0 < m then grid A (SampleGrid.testedCell A g f) P u v / m else g none := by
  dsimp only
  have hp := post_paid h P (cover A u) (cover A v)
  rw [sample, payoff_read, FiniteMenu.observe_form _ hp.supported, eval_rectangle]
  simp only [decide_eq_true_eq]
  by_cases hm : 0 < mass f P (cover A u) (cover A v)
  · rw [ite_eq_right hm.not_ge, ite_eq_left hm, payoff_widen, eq_div_iff hm.ne', mul_comm]
    exact rows_law A hF g hf P (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _) hd hp
  · rw [ite_eq_left (le_of_not_gt hm), ite_eq_right hm, payoff]

/-- All previously proved output laws for the real-reply program transfer. -/
theorem sample_eq (hf : IsSubmodular f) (P : Finset α) {u v : List ι}
    (hd : Disjoint (cover A u) (cover A v)) (h : List (Finset α)) :
    payoff (FiniteMenu.menu F) f g (sample A hF P u v h) =
      SampleGrid.Program.mean f g (SampleGrid.sample A P u v) :=
  (sample_law A hF g hf P hd h).trans (SampleGrid.sample_law A g hf P hd).symm

end
end SFM.MeasuredSample
