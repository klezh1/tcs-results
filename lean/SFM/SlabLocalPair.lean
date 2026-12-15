module

public import SFM.SlabLocal

/-!
# Choosing the directed pair in a sampled slab

The cut witnessing a large width uses whole atoms. In contrast, the
constrained minima defining the directed pair costs range over all subsets
of individual labels. Only the winning pair needs to be disclosed.
-/

@[expose] public section
namespace SFM.SlabLocal
open Finset Interleave Slab Widths
noncomputable section

variable {α ι σ β : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β}

def slice (D : Layout α ι σ) (s : σ) (X : Finset α) : Finset (D.region s) :=
  X.subtype (· ∈ D.region s)

@[simp] theorem mem_slice {s : σ} {X : Finset α} {i : D.region s} :
    i ∈ slice D s X ↔ i.val ∈ X := mem_subtype

theorem slice_map (D : Layout α ι σ) (s : σ) (X : Finset α) :
    (slice D s X).map (inclusion (D.region s)) = X ∩ D.region s := by
  rw [slice, inclusion, subtype_map]
  ext x; simp

/-- Only pairs in distinct atoms of this slab are eligible. -/
def pairs (D : Layout α ι σ) (s : σ) : Finset (↥(D.region s) × ↥(D.region s)) :=
  univ.filter fun e => D.rep e.1 ≠ D.rep e.2

@[simp] theorem mem_pairs {s : σ} {i j : D.region s} :
    (i, j) ∈ pairs D s ↔ D.rep i ≠ D.rep j := by simp [pairs]

theorem pairs_ne {s : σ} {i j : D.region s} (he : (i, j) ∈ pairs D s) : i ≠ j :=
  fun h => (mem_pairs.mp he) (by rw [h])

theorem cut_slices {s : σ} {S T : Finset α} (hc : Cut D.A (D.atoms s) S T) :
    slice D s T = (slice D s S)ᶜ := by
  ext i
  rw [mem_compl, mem_slice, mem_slice]
  have hi : i.val ∈ S ∪ T := hc.whole.symm ▸ i.property
  exact ⟨fun h => disjoint_left.mp hc.disjoint.symm h, (mem_union.mp hi).resolve_left⟩

theorem cut_pairs {s : σ} {S T : Finset α} (hc : Cut D.A (D.atoms s) S T)
    (i : D.region s) (hi : i ∈ slice D s S) (j : D.region s) (hj : j ∈ slice D s T) :
    (i, j) ∈ pairs D s := by
  have hm (x : D.region s) : (x.val ∈ S → D.rep x ∈ S) ∧ (x.val ∈ T → D.rep x ∈ T) := by
    obtain ⟨a, ha, hx⟩ := (mem_cover_iff D.A (D.atoms s) x).mp x.property
    rw [D.same a x hx]
    rcases hc.atoms a ha with hs | ht
    · exact ⟨fun _ => hs (D.inside a), fun h =>
        False.elim (disjoint_left.mp hc.disjoint (hs hx) h)⟩
    · exact ⟨fun h => False.elim (disjoint_left.mp hc.disjoint h (ht hx)),
        fun _ => ht (D.inside a)⟩
  apply mem_pairs.mpr
  intro he
  exact disjoint_left.mp hc.disjoint ((hm i).1 (mem_slice.mp hi)) (he.symm ▸ (hm j).2 (mem_slice.mp hj))

variable (v : Visit D r) (s : σ)

/-- The local table uses the actual sign base of the reference order. -/
def table : Finset (D.region s) → ℝ :=
  SignBase.minor (inclusion (D.region s)) (Widths.residual v.f v.b) (D.start s)

theorem table_submodular : IsSubmodular (table v s) :=
  SignBase.minor_submodular _ (submodular_residual v.submodular v.b) _

theorem table_nonneg (X : Finset (D.region s)) : 0 ≤ table v s X := by
  rw [table, SignBase.minor, tight v (start_initial D s), sub_zero]
  exact residual_nonneg v.base _

theorem table_empty : table v s ∅ = 0 := SignBase.minor_empty _ _ _

theorem table_full : table v s univ = 0 := by
  rw [table, SignBase.minor, map_inclusion_univ, tight v (start_initial D s),
    show D.start s ∪ D.region s = stop D s from rfl, tight v (stop_initial D s), sub_zero]

theorem table_slice (X : Finset α) : table v s (slice D s X) = cost v s X := by
  rw [table, SignBase.minor, slice_map, tight v (start_initial D s), sub_zero]
  rfl

theorem cut_width {S T : Finset α} (hc : Cut D.A (D.atoms s) S T) :
    table v s (slice D s S) + table v s (slice D s T) = mass v.f (D.start s) S T := by
  have he : S ∪ T = D.region s := hc.whole
  have hs : S ⊆ D.region s := he ▸ subset_union_left
  have ht : T ⊆ D.region s := he ▸ subset_union_right
  have hb := lift_total D.A r v.submodular (D.region_pairwise s) (D.region_lift v.lift s)
  rw [← hc.whole, sum_union hc.disjoint] at hb
  rw [table_slice, table_slice, cost_eq v hs, cost_eq v ht, mass, union_assoc]
  linarith only [hb]

def directed (e : ↥(D.region s) × ↥(D.region s)) :=
  table v s (pairCut (table v s) e.1 e.2)

/-- A maximizer is chosen from pair costs, without knowledge of the minimizer. -/
def Winner (i j : D.region s) : Prop :=
  (i, j) ∈ pairs D s ∧ ∀ e ∈ pairs D s, directed v s e ≤ directed v s (i, j)

def Calibrated : Prop :=
  ∃ S T, Cut D.A (D.atoms s) S T ∧ v.L s ≤ 4 * mass v.f (D.start s) S T

theorem directed_le_cost {i j : D.region s} (he : (i, j) ∈ pairs D s) (X : Finset α)
    (hi : i.val ∈ X) (hj : j.val ∉ X) : directed v s (i, j) ≤ cost v s X := by
  rw [← table_slice]
  exact (pairCut_spec _ (pairs_ne he)).2 _ (mem_slice.mpr hi) (fun h => hj (mem_slice.mp h))

theorem side_bound {S T : Finset (D.region s)} (ht : T = Sᶜ)
    (hp : ∀ i ∈ S, ∀ j ∈ T, (i, j) ∈ pairs D s)
    {M : ℝ} (hm : ∀ e ∈ pairs D s, directed v s e ≤ M) :
    table v s S ≤ (S.card : ℝ) * T.card * M := by
  subst T
  have hw := witness_cut_bound (table_submodular v s) (table_nonneg v s)
    (table_empty v s) (table_full v s) S (pairCut (table v s))
    (fun i hi j hj => (pairCut_spec _ (pairs_ne (hp i hi j hj))).1)
  refine hw.trans ?_
  calc
    _ ≤ ∑ _i ∈ S, ∑ _j ∈ Sᶜ, M :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => hm _ (hp i hi j hj)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, mul_assoc]

/-- Since the two sides have a total of at most k labels, twice the
product of their sizes is at most k² / 2. -/
theorem max_bound {k M : ℝ} (hk : ((D.region s).card : ℝ) ≤ k)
    (hc : Calibrated v s) (hM : 0 ≤ M) (hm : ∀ e ∈ pairs D s, directed v s e ≤ M) :
    v.L s ≤ 2 * k ^ 2 * M := by
  obtain ⟨S, T, h, hl⟩ := hc
  rw [← cut_width v s h] at hl
  have ht := cut_slices h
  have ha := side_bound v s ht (cut_pairs h) hm
  have hb := side_bound v s (show slice D s S = (slice D s T)ᶜ by rw [ht, compl_compl])
    (fun _ hj _ hi => mem_pairs.mpr (mem_pairs.mp (cut_pairs h _ hi _ hj)).symm) hm
  have hcard : ((slice D s S).card : ℝ) + (slice D s T).card ≤ k := by
    rw [ht, ← Nat.cast_add, card_add_card_compl, Fintype.card_coe]
    exact hk
  have hprod : 4 * ((slice D s S).card : ℝ) * (slice D s T).card ≤ k ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) hcard 2,
      sq_nonneg (((slice D s S).card : ℝ) - (slice D s T).card)]
  linarith only [hl, ha, hb, mul_le_mul_of_nonneg_right hprod hM]

theorem exists_winner (hc : Calibrated v s) (hL : 0 < v.L s) :
    ∃ i j, Winner v s i j := by
  have hn : (pairs D s).Nonempty := by
    by_contra h
    have hz := max_bound v s le_rfl hc (le_refl 0)
      (fun e he => False.elim (h ⟨e, he⟩))
    rw [mul_zero] at hz
    exact hL.not_ge hz
  obtain ⟨⟨i, j⟩, he, hm⟩ := exists_max_image _ (directed v s) hn
  exact ⟨i, j, he, hm⟩

theorem winner_bound {k : ℝ} (hk : ((D.region s).card : ℝ) ≤ k)
    (hc : Calibrated v s) {i j : D.region s} (hw : Winner v s i j)
    (X : Finset α) (hi : i.val ∈ X) (hj : j.val ∉ X) :
    v.L s ≤ 2 * k ^ 2 * cost v s X := by
  have h := max_bound v s hk hc (table_nonneg v s _) hw.2
  exact h.trans (mul_le_mul_of_nonneg_left (directed_le_cost v s hw.1 X hi hj) (by positivity))

end
end SFM.SlabLocal
