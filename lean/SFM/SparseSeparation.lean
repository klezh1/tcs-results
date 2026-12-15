module
public import SFM.SparseSelection
public import SFM.Anchor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Separating coordinates from a short list of subsets

Only the pseudometric axioms enter. The absolute and clipped
versions use the same sequence of ball-growth tests. The
construction uses no oracle values and permits zero distances.
-/

@[expose] public section
namespace SFM.Sparse
open Finset Selection
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {d : α → α → ℝ}

omit [DecidableEq α] in
theorem nn (h : Anchor.Geometry univ d) (x y : α) : 0 ≤ d x y := by
  have ht := h.triangle x (mem_univ _) y (mem_univ _) x (mem_univ _)
  rw [h.self x (mem_univ _), h.symm y (mem_univ _) x (mem_univ _)] at ht
  linarith

/-- An empty trial can never witness a hit. Replace its coordinate by zero. -/
def distTo (d : α → α → ℝ) (s : α → Bool) (x : α) : ℝ :=
  let A := univ.filter (fun y => s y = true)
  if h : A.Nonempty then A.inf' h (d x) else 0

omit [DecidableEq α] in
theorem distTo_nonneg (h : Anchor.Geometry univ d) (s : α → Bool) (x : α) :
    0 ≤ distTo d s x := by
  unfold distTo
  dsimp only
  split
  · exact le_inf' _ _ fun y _ => nn h x y
  · exact le_rfl

omit [DecidableEq α] in
theorem distTo_lip (h : Anchor.Geometry univ d) (s : α → Bool) (x y : α) :
    |distTo d s x - distTo d s y| ≤ d x y := by
  have hle (i j : α) : distTo d s i ≤ d i j + distTo d s j := by
    let A := univ.filter (fun y => s y = true)
    by_cases hA : A.Nonempty
    · obtain ⟨z, hz, he⟩ := exists_mem_eq_inf' hA (d j)
      have ht := (inf'_le (d i) hz).trans (h.triangle i (mem_univ _) j (mem_univ _) z (mem_univ _))
      simpa only [distTo, show (univ.filter fun y => s y = true) = A from rfl,
        dite_eq_left hA, he] using ht
    · simp only [distTo, show (univ.filter fun y => s y = true) = A from rfl,
        dite_eq_right hA, add_zero]
      exact nn h _ _
  have he := hle y x
  rw [h.symm y (mem_univ _) x (mem_univ _)] at he
  exact abs_le.mpr ⟨by linarith, by linarith only [hle x y]⟩

private def ball (d : α → α → ℝ) (x : α) (r : ℝ) :=
  univ.filter (fun y => d x y ≤ r)

omit [DecidableEq α] in
private theorem radius (h : Anchor.Geometry univ d) (x : α) {r : ℝ} (hr : 0 ≤ r) :
    0 < (ball d x r).card :=
  card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, (h.self _ (mem_univ _)).le.trans hr⟩⟩

private theorem growth {n : ℕ} (a : ℕ → ℕ) (ha : 0 < a 0)
    (h : a (levels n) ≤ n) : ∃ j < levels n, a (j + 1) ≤ 2 * a j := by
  by_contra! he
  have hc (j : ℕ) (hj : j ≤ levels n) : 2 ^ j ≤ a j := by
    induction j with
    | zero => rw [pow_zero]; exact ha
    | succ j ih =>
      rw [pow_succ, Nat.mul_comm]
      exact (Nat.mul_le_mul_left _ (ih (Nat.le_of_succ_le hj))).trans (he j hj).le
  exact (pow_levels n).not_ge ((hc _ le_rfl).trans h)

omit [DecidableEq α] in
private theorem hit_distance {x y : α} {r t : ℝ} {s : α → Bool}
    (hs : success (ball d x r) (ball d y t) s) :
    distTo d s x ≤ r ∧ t ≤ distTo d s y := by
  obtain ⟨⟨u, hu, he⟩, hn⟩ := hs
  let A := univ.filter (fun y => s y = true)
  have hm : u ∈ A := mem_filter.mpr ⟨mem_univ _, he⟩
  have hA : A.Nonempty := ⟨u, hm⟩
  simp only [distTo, show (univ.filter fun y => s y = true) = A from rfl,
    dite_eq_left hA]
  refine ⟨(inf'_le (d x) hm).trans (mem_filter.mp hu).2, le_inf' _ _ fun z hz => ?_⟩
  apply le_of_not_gt
  intro h
  have hz' := hn z (mem_filter.mpr ⟨mem_univ _, h.le⟩)
  exact Bool.false_ne_true (hz'.symm.trans (mem_filter.mp hz).2)

omit [DecidableEq α] in
private theorem choose_ball (h : Anchor.Geometry univ d)
    (x y : α) {r t : ℝ} (hr : 0 ≤ r) (ht : r + t < d x y)
    (hb : (ball d y t).card ≤ 2 * (ball d x r).card) :
    ∃ k : Fin (levels (Fintype.card α)), Fits k (ball d x r) (ball d y t) := by
  let m := (ball d x r).card
  have hs := (Nat.log_le_clog 2 m).trans (Nat.clog_mono_right 2 (card_le_univ (ball d x r)))
  refine ⟨⟨Nat.log 2 m, Nat.lt_succ_of_le hs⟩, ?_, Nat.pow_log_le_self 2
    (radius h x hr).ne', Nat.lt_pow_succ_log_self (by decide) _, hb⟩
  apply disjoint_left.mpr
  intro z hz hz'
  have he := h.triangle x (mem_univ _) z (mem_univ _) y (mem_univ _)
  rw [h.symm z (mem_univ _) y (mem_univ _)] at he
  exact ht.not_ge (he.trans (add_le_add (mem_filter.mp hz).2 (mem_filter.mp hz').2))

omit [DecidableEq α] in
private theorem inner_ball (h : Anchor.Geometry univ d)
    {x y : α} {a : ℝ} (ha : 0 < a) (hd : a / 2 ≤ d x y) :
    let n := Fintype.card α
    let g := a / (16 * (levels n : ℝ))
    ∃ A B : Finset α, (∃ k : Fin (levels n), Fits k A B) ∧
      ∀ s, success A B s →
        (distTo d s x + g ≤ distTo d s y ∧ distTo d s x + g ≤ a) ∨
        (distTo d s y + g ≤ distTo d s x ∧ distTo d s y + g ≤ a) := by
  let n := Fintype.card α
  let g := a / (16 * (levels n : ℝ))
  let S := fun i (j : ℕ) => ball d i ((j : ℝ)*g)
  have hp : (0 : ℝ) < levels n := by exact_mod_cast levels_pos n
  have hg : 0 < g := by unfold g; positivity
  obtain ⟨j, hj, hb⟩ := growth (n := n) (fun j => max (S x j).card (S y j).card)
    (lt_of_lt_of_le (radius h x (show 0 ≤ (0 : ℕ) * g by positivity)) (le_max_left _ _))
    (max_le (card_le_univ _) (card_le_univ _))
  let r := (j : ℝ) * g
  let t := ((j+1 : ℕ) : ℝ) * g
  have ht : t = r + g := by unfold t r; push_cast; ring
  have ht' : t ≤ a / 16 := by
    calc
      _ ≤ (levels n : ℝ) * g :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hg.le
      _ = _ := by unfold g; field_simp
  have hr : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) hg.le
  have hd' : r + t < d x y := by linarith
  rcases le_total (S y j).card (S x j).card with hs | hs
  · rw [max_eq_left hs] at hb
    refine ⟨S x j, S y (j+1), choose_ball h x y hr hd' ((le_max_right _ _).trans hb),
      fun s hhit => Or.inl ?_⟩
    obtain ⟨hu,hv⟩ := hit_distance (r := r) (t := t) hhit
    change distTo d s x + g ≤ _ ∧ distTo d s x + g ≤ _
    constructor <;> linarith
  · rw [max_eq_right hs] at hb
    rw [h.symm x (mem_univ _) y (mem_univ _)] at hd'
    refine ⟨S y j, S x (j+1), choose_ball h y x hr hd' ((le_max_left _ _).trans hb),
      fun s hhit => Or.inr ?_⟩
    obtain ⟨hu,hv⟩ := hit_distance (r := r) (t := t) hhit
    change distTo d s y + g ≤ _ ∧ distTo d s y + g ≤ _
    constructor <;> linarith


private theorem witnesses (h : Anchor.Geometry univ d)
    (T : Finset (α × α)) (a : α × α → ℝ)
    (ha : ∀ u ∈ T, 0 < a u) (hd : ∀ u ∈ T, a u / 2 ≤ d u.1 u.2) :
    let n := Fintype.card α
    ∃ s : Slot n → α → Bool, ∀ u ∈ T, ∃ z,
      let g := a u / (16 * (levels n : ℝ))
      (distTo d (s z) u.1 + g ≤ distTo d (s z) u.2 ∧ distTo d (s z) u.1 + g ≤ a u) ∨
      (distTo d (s z) u.2 + g ≤ distTo d (s z) u.1 ∧ distTo d (s z) u.2 + g ≤ a u) := by
  have hh := fun u hu => inner_ball h (ha u hu) (hd u hu)
  choose! A B hab using hh
  obtain ⟨s, hs⟩ := hit_list T A B (fun u hu => (hab u hu).1)
  refine ⟨s, fun u hu => ?_⟩
  obtain ⟨z, hz⟩ := hs u hu
  exact ⟨z, (hab u hu).2 _ hz⟩

omit [DecidableEq α] in
theorem distTo_clip_lip (h : Anchor.Geometry univ d) (s : α → Bool) (H : ℝ) (x y : α) :
    |min H (distTo d s x) - min H (distTo d s y)| ≤ d x y := by
  have hp := nn h x y
  have hh := abs_le.mp (distTo_lip h s x y)
  rw [abs_le]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

/-- Clipping at the requested height, with no dependence on aspect ratio. -/
theorem clipped (h : Anchor.Geometry univ d) {H : ℝ} (hH : 0 < H) :
    ∃ v : Slot (Fintype.card α) → α → ℝ, (∀ z i, 0 ≤ v z i ∧ v z i ≤ H) ∧
      (∀ z i j, |v z i - v z j| ≤ d i j) ∧
      ∀ i j, H / 2 ≤ d i j → ∃ z,
        H / (16 * (levels (Fintype.card α) : ℝ)) ≤ |v z i - v z j| := by
  let T := univ.filter (fun u : α × α => H / 2 ≤ d u.1 u.2)
  obtain ⟨s, hs⟩ := witnesses h T (fun _ => H) (fun _ _ => hH)
    (fun _ hu => (mem_filter.mp hu).2)
  refine ⟨fun z i => min H (distTo d (s z) i),
    fun z i => ⟨le_min hH.le (distTo_nonneg h _ _), min_le_left _ _⟩,
    fun z => distTo_clip_lip h (s z) H, ?_⟩
  intro i j hij
  obtain ⟨z, hz⟩ := hs (i,j) (mem_filter.mpr ⟨mem_univ _, hij⟩)
  refine ⟨z, ?_⟩
  dsimp only at hz ⊢
  rcases hz with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have h₃ := le_min h₂ h₁
    exact le_trans (by linarith only [h₃, min_le_right H (distTo d (s z) i)])
      (neg_le_abs (min H (distTo d (s z) i) - min H (distTo d (s z) j)))
  · have h₃ := le_min h₂ h₁
    exact le_trans (by linarith only [h₃, min_le_right H (distTo d (s z) j)])
      (le_abs_self (min H (distTo d (s z) i) - min H (distTo d (s z) j)))

/-- Unclipped coordinates, giving all pairs their own scale in one list. -/
theorem separate (h : Anchor.Geometry univ d) :
    ∃ v : Slot (Fintype.card α) → α → ℝ,
      (∀ z i j, |v z i - v z j| ≤ d i j) ∧ ∀ i j, ∃ z,
        d i j / (16 * (levels (Fintype.card α) : ℝ)) ≤ |v z i - v z j| := by
  let T := univ.filter (fun u : α × α => 0 < d u.1 u.2)
  obtain ⟨s, hs⟩ := witnesses h T (fun u => d u.1 u.2)
    (fun _ hu => (mem_filter.mp hu).2) (fun u _ => by linarith only [nn h u.1 u.2])
  refine ⟨fun z i => distTo d (s z) i, fun z => distTo_lip h (s z), ?_⟩
  intro i j
  rcases (nn h i j).eq_or_lt with hz | hp
  · have ht := levels_pos (Fintype.card α)
    refine ⟨(⟨0, ht⟩, ⟨0, by positivity⟩), ?_⟩
    rw [← hz, zero_div]
    exact abs_nonneg _
  obtain ⟨z, hz⟩ := hs (i,j) (mem_filter.mpr ⟨mem_univ _, hp⟩)
  refine ⟨z, ?_⟩
  dsimp only at hz ⊢
  rcases hz with ⟨h₁,_⟩ | ⟨h₁,_⟩
  · exact le_trans (by linarith only [h₁]) (neg_le_abs (distTo d (s z) i - distTo d (s z) j))
  · exact le_trans (by linarith only [h₁]) (le_abs_self (distTo d (s z) i - distTo d (s z) j))

end
end SFM.Sparse
