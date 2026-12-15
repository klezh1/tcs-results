module

public import SFM.BaseFieldWindows
public import SFM.Intervals
import Mathlib.Tactic.Positivity

/-!
# Disjoint enlargements at a fixed direction and parity

Use all positions in the half-open enlarged interval. Both signs have the
same preceding prefix outside it. Ordering the cells in decreasing index
makes their enlargements consecutive in any decreasing center order.
-/

@[expose] public section
namespace SFM.BaseField.Windows
open Finset Widths Folds Intervals Greedy Lovasz SignBase Transport
noncomputable section

variable {α W Z : Type*} [Fintype α] [DecidableEq α]
  {h t : ℝ} {i j : ℤ} {q φ : α → ℝ} {f : Finset α → ℝ}

def inside (h : ℝ) (j : ℤ) (x : ℝ) : Prop :=
  lo h j - h/4 ≤ x ∧ x < hi h j + h/4

instance (h : ℝ) (j : ℤ) (x : ℝ) : Decidable (inside h j x) := by
  unfold inside
  infer_instance

abbrev Region (h : ℝ) (j : ℤ) (q : α → ℝ) := {a // inside h j (q a)}

def labels (h : ℝ) (j : ℤ) (q : α → ℝ) : Region h j q ↪ α :=
  Function.Embedding.subtype _

def preceding (h : ℝ) (j : ℤ) (q : α → ℝ) := upperSet q (hi h j + h/4)

omit [DecidableEq α] in
theorem labels_iff (h : ℝ) (j : ℤ) (q : α → ℝ) (a : α) :
    a ∈ univ.map (labels h j q) ↔ inside h j (q a) := by
  constructor
  · intro ha
    obtain ⟨x,_,rfl⟩ := mem_map.mp ha
    exact x.property
  · intro ha
    exact mem_map.mpr ⟨⟨a,ha⟩,mem_univ _,rfl⟩

theorem whole (hh : 0 < h) (j : ℤ) (q : α → ℝ) :
    preceding h j q ∪ univ.map (labels h j q) = upperSet q (lo h j - h / 4) := by
  ext a
  rw [mem_union, labels_iff, preceding, mem_upperSet, mem_upperSet, inside]
  unfold lo hi
  constructor
  · rintro (h' | h')
    · linarith
    · exact h'.1
  · intro h'
    exact (le_or_gt (((j : ℝ)+1)*h+h/4) (q a)).imp_right (fun hu => ⟨h',hu⟩)

theorem restricted_profile (hφ : ∀ a, |φ a| ≤ h/4)
    (hl : lo h j < t) (hu : t ≤ hi h j) (f : Finset α → ℝ) (q : α → ℝ) :
    let e := labels h j q
    profile (minor e f (preceding h j q)) (q ∘ e) (φ ∘ e) t = profile f q φ t := by
  refine profile_minor (labels h j q) f q φ hl hu hφ fun a => ?_
  simpa only [mem_map, mem_univ, true_and, inside] using labels_iff h j q a

theorem restricted_sweep (hφ : ∀ a, |φ a| ≤ h/4)
    (j : ℤ) (f : Finset α → ℝ) (q : α → ℝ) (R : Finset ℝ) :
    let e := labels h j q
    sweep R (lo h j) (hi h j) (profile (minor e f (preceding h j q)) (q ∘ e) (φ ∘ e)) =
      sweep R (lo h j) (hi h j) (profile f q φ) := by
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hy
  exact congrArg (levelGap R y * ·) (restricted_profile hφ hl hu f q)

theorem dispersed (hh : 0 < h) (hij : j < i) (hp : i % 2 = j % 2) :
    hi h j + h/4 ≤ lo h i - h/4 := by
  have hji : j + 2 ≤ i := by omega
  have hji' : (j : ℝ) + 2 ≤ i := by exact_mod_cast hji
  unfold lo hi
  linarith only [mul_le_mul_of_nonneg_right hji' hh.le, hh]

theorem unique_index (hh : 0 < h) (hp : i % 2 = j % 2)
    {x : ℝ} (hi : inside h i x) (hj : inside h j x) : i = j := by
  rcases lt_trichotomy i j with he|he|he
  · exact (hi.2.not_ge ((dispersed hh he hp.symm).trans hj.1)).elim
  · exact he
  · exact (hj.2.not_ge ((dispersed hh he hp).trans hi.1)).elim

structure Parity (index : W → ℤ) : Prop where
  inj : Function.Injective index
  fixed : ∀ i j, index i % 2 = index j % 2

variable {index : W → ℤ}

omit [DecidableEq α] in
theorem Parity.card [Fintype W] (hp : Parity index) (hh : 0 < h) (q : α → ℝ)
    (hw : ∀ w, ∃ a, inside h (index w) (q a)) :
    Fintype.card W ≤ Fintype.card α := by
  choose a ha using hw
  refine Fintype.card_le_of_injective a fun i j hij =>
    hp.inj (unique_index hh (hp.fixed i j) (ha i) ?_)
  rw [hij]
  exact ha j

theorem Parity.chain [LinearOrder W] (hp : Parity index) (hh : 0 < h) (q : α → ℝ)
    (hord : ∀ i j, i < j → index j < index i) :
    Chain (fun k => preceding h (index k) q) (fun k => labels h (index k) q) := by
  constructor
  · intro k
    exact disjoint_left.mpr fun a ha hb =>
      ((labels_iff _ _ _ _).mp hb).2.not_ge ((mem_upperSet _ _ _).mp ha)
  · intro k l hkl
    rw [whole hh]
    exact fun _ ha => (mem_upperSet _ _ _).mpr
      ((dispersed hh (hord k l hkl) (hp.fixed k l)).trans ((mem_upperSet _ _ _).mp ha))

theorem Parity.widths [Fintype W] [Fintype Z] (hp : Parity index) (hh : 0 < h)
    (hf : IsSubmodular f) (he : f ∅ = 0) (q : α → ℝ) (v : Z → α → ℝ) :
    (∑ k, ∑ z, centeredWidth (minor (labels h (index k) q) f (preceding h (index k) q))
      (q ∘ labels h (index k) q) (v z ∘ labels h (index k) q)) ≤
      ∑ z, centeredWidth f q (v z) := by
  let := LinearOrder.lift' (fun k => -(index k)) (fun i j hij => hp.inj (neg_injective hij))
  have hc := hp.chain hh q (fun i j hij => neg_lt_neg_iff.mp hij)
  obtain ⟨p, hs⟩ := exists_sorted q
  have hr : Consecutive p.toEmbedding (fun k => preceding h (index k) q)
      (fun k => labels h (index k) q) := by
    intro k
    rw [whole hh]
    constructor <;> intro a ha b hb <;>
      exact (mem_upperSet _ _ _).mpr (((mem_upperSet _ _ _).mp ha).trans (hs b a hb))
  have ht := greedy_tight he _ hr
  have hb := isBase_greedyOn p.toEmbedding hf he
  have hl : loss f q (greedyOn p.toEmbedding f univ) = 0 :=
    sub_eq_zero.mpr (greedyOn_attains p.toEmbedding he q hs)
  simpa only [hl, mul_zero, add_zero] using local_widths hf he hb hc ht univ q v

end
end SFM.BaseField.Windows
