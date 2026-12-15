module

public import SFM.BaseFieldMeasured

/-!
# Primary fields restricted to live representatives

The stratum bank stays on its original vertex set. A later history can
remove vertices, replace the live atoms or allow different atoms to use
the same vertex. Folding commutes with this map, so the family and all
its breakpoints retain their original direction indices.
-/

@[expose] public section
namespace SFM.BaseField.Windows
open Finset Widths Folds
noncomputable section

variable {V ι H : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
  {μ : V → V → ℝ} {n : ℕ} {A ζ ε : ℝ} {f : Finset ι → ℝ}

def pull (S : Bank μ A ζ n) (ε : ℝ) (e : ι → V)
    (d : Direction (Fintype.card V) n) :=
  angle ε ζ d.1.val ((S d.1).raw d.2.1 ∘ e) d.2.2.val

omit [Fintype ι] [DecidableEq ι] in
theorem pull_bound (S : Bank μ A ζ n) (e : ι → V) (he : 0 ≤ ε) (he' : ε < 1)
    (hz : 0 < ζ) (d : Direction (Fintype.card V) n) (i : ι) :
    |pull S ε e d i| ≤ height ζ d / 4 := by
  obtain ⟨hx,hx'⟩ := (S d.1).raw_range (span_pos hz d.1.val).le d.2.1 (e i)
  unfold pull angle height
  simp only [Function.comp_apply]
  linarith only [offset_abs he he' hz hx hx' (Nat.le_of_lt_succ d.2.2.isLt)]

theorem pull_total (S : Bank μ A ζ n) (e : ι → V) (q : V → ℝ)
    (he : 0 ≤ ε) (he' : ε < 1) (hz : 0 < ζ) (hf : f ∅ = 0)
    (G : Grids (Fintype.card V) n)
    (hg : ∀ d, Grid (grid G d) (q ∘ e) (pull S ε e d)) :
    (∑ z, centeredWidth f (q ∘ e) (primaryMap S ε q z ∘ e)) =
      ∑ x : Index ζ G, piece (q ∘ e) G f (pull S ε e) x := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_sigma, Fintype.sum_sigma]
  have hp : primaryMap S ε q none ∘ e = positions (q ∘ e) := rfl
  rw [hp, positions_width hf, zero_add]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  have hq := angle_full he he' hz (v := (S j).raw z ∘ e)
    (fun i => (S j).raw_range (span_pos hz j.val).le z (e i))
    hf (q ∘ e) (G j z) (fun k hk => hg ⟨j,z,⟨k,Nat.lt_succ_of_le hk⟩⟩)
  refine hq.symm.trans ?_
  rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ t ∈ G j z k,
    levelGap (G j z k) t * profile f (q ∘ e) (angle ε ζ j.val ((S j).raw z ∘ e) k) t)]
  refine sum_congr rfl fun k _ => ?_
  let d : Direction (Fintype.card V) n := ⟨j,z,k⟩
  exact (sweep_split (height_pos hz d) (grid G d) (profile f (q ∘ e) (pull S ε e d))).symm

theorem pull_split [Fintype H] [DecidableEq H]
    (S : Bank μ A ζ n) (e : ι → V) (q : V → ℝ) (q' : ι → ℝ) (hq : q ∘ e = q')
    (he : 0 ≤ ε) (he' : ε < 1) (hz : 0 < ζ) (hf : f ∅ = 0)
    (G : Grids (Fintype.card V) n)
    (hg : ∀ d, Grid (grid G d) q' (pull S ε e d))
    (classify : Index ζ G → Option H) :
    (∑ z, centeredWidth f q' (primaryMap S ε q z ∘ e)) =
      (∑ i, ∑ x : {w // classify w = some i}, piece q' G f (pull S ε e) x.val) +
        ∑ x : {w // classify w = none}, piece q' G f (pull S ε e) x.val := by
  subst q'
  rw [pull_total S e q he he' hz hf G hg, ← Fintype.sum_fiberwise classify,
    Fintype.sum_option, add_comm]

/-- The two selected labels need not be distinct by hypothesis. The
opposite signs rule out coincidence of their raw vertices. -/
theorem pull_pair (S : Bank μ A ζ n) (e : ι → V) (q : ι → ℝ)
    (he : 0 < ε) (he' : ε < 1) (hz : 0 < ζ) (hn : (n : ℝ)*ε ≤ 1/2) (hA : 1 ≤ A)
    (d : Direction (Fintype.card V) n) {i j : ι} {θ : ℝ}
    (hd : μ (e i) (e j) = 0 ∨ ζ ≤ μ (e i) (e j))
    (hi : i ∈ Plus q (pull S ε e d) θ) (hj : j ∈ Minus q (pull S ε e d) θ) :
    |q i - q j| ≤ height ζ d / 2 ∧ height ζ d ≤ (4 * A / ε) * μ (e i) (e j) := by
  obtain ⟨h₁,h₂,hq⟩ := pair_signs hi hj
  refine ⟨?_,?_⟩
  · linarith only [hq, pull_bound S e he.le he' hz d i, pull_bound S e he.le he' hz d j]
  · have hw := (S d.1).raw_range (span_pos hz d.1.val).le d.2.1
    exact opposite_price he he' hz
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ d.1.isLt)) he.le).trans hn)
      (hw (e i)).1 (hw (e i)).2 (hw (e j)).1 (hw (e j)).2
      (Nat.le_of_lt_succ d.2.2.isLt) h₁ h₂ hA
      ((S d.1).raw_lip (zero_le_one.trans hA) d.2.1 (e i) (e j)) hd

end
end SFM.BaseField.Windows
