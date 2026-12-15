module

public import SFM.RepairStripChoice

/-!
# Distinct physical addresses for primary profiles

All intervals of all windows share one set of original measurements
for a given fold. Splitting an interval at a new boundary needs no
extra query. Both signs, including equality at a breakpoint, are kept.
-/

@[expose] public section
namespace SFM.Repair

open Finset Kernels FiniteMenu Folds Widths
open scoped Classical
noncomputable section

variable {α Q ι : Type} [Fintype α] (q φ : α → ℝ)

def scorePairs : Finset (ℝ × ℝ) := univ.image (fun i => (q i, φ i))

theorem pair_count (D : Finset α) (u v : ℝ)
    (h : ∀ i ∉ D, φ i = u ∨ φ i = v) :
    (scorePairs q φ).card ≤ 2 * (levels q).card + D.card := by
  let P := (levels q).image (fun t => (t, u))
  let M := (levels q).image (fun t => (t, v))
  let E := D.image (fun i => (q i, φ i))
  have hs : scorePairs q φ ⊆ P ∪ M ∪ E := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    by_cases hi : i ∈ D
    · exact mem_union_right _ (mem_image_of_mem _ hi)
    apply mem_union_left
    rcases h i hi with he | he
    · rw [he]
      exact mem_union_left _ (mem_image_of_mem (fun t => (t, u)) (mem_levels q i))
    · rw [he]
      exact mem_union_right _ (mem_image_of_mem (fun t => (t, v)) (mem_levels q i))
  have hP : P.card ≤ (levels q).card := card_image_le
  have hM : M.card ≤ (levels q).card := card_image_le
  have hE : E.card ≤ D.card := card_image_le
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (by omega)) hE))

def changes : Finset ℝ := levels (q + φ) ∪ levels (q - φ)

theorem changes_card : (changes q φ).card ≤ 2 * (scorePairs q φ).card := by
  have side (op : ℝ → ℝ → ℝ) :
      (levels fun i => op (q i) (φ i)).card ≤ (scorePairs q φ).card := by
    have e : levels (fun i => op (q i) (φ i)) =
        (scorePairs q φ).image (fun z => op z.1 z.2) := by
      rw [scorePairs, image_image]
      rfl
    rw [e]
    exact card_image_le
  rw [changes, two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (side (· + ·)) (side (· - ·)))

variable [DecidableEq α] [DecidableEq Q] (proj : Finset α → Q)

def primary : Finset Q :=
  insert (proj ∅) ((changes q φ).biUnion fun t =>
    four proj (upperSet (q + φ) t) (upperSet (q - φ) t))

theorem primary_card :
    (primary q φ proj).card ≤ 8 * (scorePairs q φ).card + 1 := by
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply card_biUnion_le.trans
  refine (sum_le_sum (fun t _ =>
    four_card proj (upperSet (q + φ) t) (upperSet (q - φ) t))).trans ?_
  simp only [sum_const, smul_eq_mul]
  have h := changes_card q φ
  omega

theorem primary_cover (s : ℝ) :
    four proj (upperSet (q + φ) s) (upperSet (q - φ) s) ⊆ primary q φ proj := by
  let T := (changes q φ).filter (fun y => s ≤ y)
  have hp (i : α) : (q + φ) i ∈ changes q φ :=
    mem_union_left _ (mem_levels _ i)
  have hn (i : α) : (q - φ) i ∈ changes q φ :=
    mem_union_right _ (mem_levels _ i)
  by_cases ht : T.Nonempty
  · let t := T.min' ht
    obtain ⟨hc, hst⟩ : t ∈ changes q φ ∧ s ≤ t := mem_filter.mp (min'_mem _ ht)
    have he (x : α → ℝ) (hx : ∀ i, x i ∈ changes q φ) :
        upperSet x s = upperSet x t := by
      ext i
      rw [mem_upperSet, mem_upperSet]
      exact ⟨fun h => min'_le T _ (mem_filter.mpr ⟨hx i, h⟩), hst.trans⟩
    rw [he _ hp, he _ hn]
    exact fun _ hy => mem_insert_of_mem (mem_biUnion.mpr ⟨t, hc, hy⟩)
  have he (x : α → ℝ) (hx : ∀ i, x i ∈ changes q φ) : upperSet x s = ∅ := by
    ext i
    exact iff_of_false
      (fun hi => ht ⟨x i, mem_filter.mpr ⟨hx i, by rwa [mem_upperSet] at hi⟩⟩)
      (notMem_empty _)
  rw [he _ hp, he _ hn]
  simp [four, primary]

/-- The same addresses support measurements on every refinement, even
numerators of cuts that will be requested in a future adaptive branch. -/
theorem primary_supported {h : List Q} (paid : primary q φ proj ⊆ h.toFinset)
    (s : ℝ) (k : ℕ) :
    (mixed proj (upperSet (q + φ) s) (upperSet (q - φ) s) k).Supported h :=
  mixed_supported proj ((primary_cover q φ proj s).trans paid) k

theorem primary_subread [Fintype ι] (t : ι → ℝ) :
    readings proj (fun i => upperSet (q + φ) (t i)) (fun i => upperSet (q - φ) (t i)) ⊆
      primary q φ proj := by
  intro z hz
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hz
  exact primary_cover q φ proj (t i) hi

theorem primary_choice [Fintype ι] [Fintype Q] (t : ι → ℝ) (k : ι → ℕ)
    {K N : ℕ} (hk : ∀ i, k i ≤ K) (hN : Fintype.card ι ≤ N)
    {F : Finset (Form Q)} (hf : profileStock Q K N ⊆ F)
    {h : List Q} (paid : primary q φ proj ⊆ h.toFinset) :
    ∃ p : Policy Q (Menu.Signs ↥F) (Option ι) (menu F).Label h 0 (Fintype.card ι),
      ∀ (w : Q → ℝ) (off : ℝ), IsSubmodular (fun A => w (proj A) - off) →
        ∀ g : Option ι → ℝ,
          let m := fun i => (k i : ℝ) * profile (fun A => w (proj A) - off) q φ (t i)
          Simulation.payoff (menu F) w g p =
            if 0 < ∑ i, m i then (∑ i, m i * g (some i)) / ∑ i, m i else g none := by
  let A := fun i => upperSet (q + φ) (t i)
  let B := fun i => upperSet (q - φ) (t i)
  have hx : masses (weights proj A B k) ⊆ F :=
    (profile_mem proj A B k hk hN).trans hf
  have hs : ∀ i, (weights proj A B k i).Supported h :=
    fun i => primary_supported q φ proj paid (t i) (k i)
  refine ⟨sample _ F hx hs, ?_⟩
  intro w off hw g
  have he (i : ι) : (weights proj A B k i).eval w =
      k i * profile (fun U => w (proj U) - off) q φ (t i) :=
    mixed_eval proj (A i) (B i) (k i) w off
  have hn (i : ι) : 0 ≤ (weights proj A B k i).eval w := by
    rw [he i]
    exact mul_nonneg (Nat.cast_nonneg _) (gap_nonneg hw _ _)
  simpa only [he] using sample_payoff _ _ hx hs w hn g

end
end SFM.Repair
