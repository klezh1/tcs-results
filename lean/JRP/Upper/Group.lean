module

public import JRP.Upper.Labels
public import JRP.Upper.Dyadic
public import JRP.Upper.Paid

/-!
On the depth calendar, the price is a sum over groups of rows with the
same cell and endpoint choice. A group lifts to one date. Deeper groups
refine earlier ones, so the marginal price of adding a row can only grow
when its endpoint moves to the right or the original price is constant.
-/

@[expose] public section
namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type}
variable {g : Series ι} {h T : ℕ} {A : Finset ι} {m : ι → ℕ}

/-- Beyond the last level, a path simply repeats its singleton leaf. -/
private theorem nested_levels {s t : ℕ} (hst : s ≤ t) (b : ℕ) :
    cell h t (idx h t b) ⊆ cell h s (idx h s b) := by
  have he (d : ℕ) : cell h d (idx h d b) = cell h (min d h) (idx h (min d h) b) := by
    simp only [cell, left, idx, width, show h - min d h = h-d by omega]
  rw [he t, he s]
  exact cell_nested (min_le_min_right h hst) (min_le_right _ _) _

private theorem label_refines {side : ι → Bool} {s t : ℕ} {i j : ι} (hst : s ≤ t)
    (he : label h m side t j = label h m side t i) :
    label h m side s j = label h m side s i := by
  have heq : idx h (t+1) (m j) = idx h (t+1) (m i) := congrArg Prod.fst he
  have hside : side j = side i := congrArg Prod.snd he
  have hj := cell_idx h (t+1) (m j)
  rw [heq] at hj
  exact Prod.ext (idx_eq (nested_levels (Nat.succ_le_succ hst) (m i) hj)) hside

/-- A later price and a smaller existing set both increase the marginal. -/
private theorem insertion_mono [DecidableEq ι] (hg : Chrono g) {a b : ℕ}
    (hab : a ≤ b ∨ g a = g b) {B : Finset ι} (hBA : B ⊆ A) (i : ι) :
    g a (insert i A) + g b B ≤ g a A + g b (insert i B) := by
  have hsub := (hg.ok a).sub A (insert i B)
  rw [union_insert, union_eq_left.mpr hBA] at hsub
  have hmono := (hg.ok a).mono (subset_inter hBA (subset_insert i B))
  have hinc : g a (insert i B) + g b B ≤ g a B + g b (insert i B) := by
    rcases hab with h | h
    · exact hg.inc h (subset_insert i B)
    · rw [h, add_comm]
  omega

variable [Fintype ι] [DecidableEq ι]

private theorem grouped_ok (hg : Chrono g) (side : ι → Bool) (d : ℕ) :
    OK (grouped h g m side d) := by
  constructor
  · exact sum_eq_zero fun k _ => by rw [bunch, filter_empty, (hg.ok _).nil]
  · intro S R hSR
    exact sum_le_sum fun k _ => (hg.ok _).mono (filter_subset_filter _ hSR)
  · intro S R
    unfold grouped
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    unfold bunch
    rw [filter_union, filter_inter_distrib]
    exact (hg.ok _).sub _ _

/-- Inserting a row changes only the group containing that row. -/
private theorem grouped_insert (h : ℕ) (g : Series ι) (m : ι → ℕ)
    (side : ι → Bool) (d : ℕ) (S : Finset ι) (i : ι) :
    grouped h g m side d (insert i S) +
        g (recover h m side d i) (bunch (label h m side d) S (label h m side d i)) =
    grouped h g m side d S +
        g (recover h m side d i) (insert i (bunch (label h m side d) S (label h m side d i))) := by
  let L := label h m side d
  let I := univ.image L
  let F := fun k => g (dest h d k)
  have hi : L i ∈ I := mem_image_of_mem L (mem_univ i)
  have he : (∑ k ∈ I.erase (L i), F k (bunch L (insert i S) k)) =
      ∑ k ∈ I.erase (L i), F k (bunch L S k) := by
    refine sum_congr rfl fun k hk => congrArg (F k) ?_
    rw [bunch, filter_insert, ite_eq_right (mem_erase.mp hk).1.symm]
    rfl
  have hself : bunch L (insert i S) (L i) = insert i (bunch L S (L i)) := by
    simp [bunch, filter_insert]
  change (∑ k ∈ I, F k (bunch L (insert i S) k)) + F (L i) (bunch L S (L i)) =
    (∑ k ∈ I, F k (bunch L S k)) + F (L i) (insert i (bunch L S (L i)))
  rw [← sum_erase_add _ _ hi, ← sum_erase_add _ _ hi, he, hself, add_right_comm]

private theorem grouped_step (hg : Chrono g) {side : ι → Bool}
    (hs : (∀ i, side i = false) ∨ (∀ s t, g s = g t)) {s t : ℕ} (hst : s ≤ t)
    (S : Finset ι) (i : ι) :
    grouped h g m side s (insert i S) + grouped h g m side t S ≤
      grouped h g m side s S + grouped h g m side t (insert i S) := by
  have hsub : bunch (label h m side t) S (label h m side t i) ⊆
      bunch (label h m side s) S (label h m side s i) := by
    intro j hj
    obtain ⟨hj, he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj, label_refines hst he⟩
  have hdate : recover h m side s i ≤ recover h m side t i ∨
      g (recover h m side s i) = g (recover h m side t i) := by
    rcases hs with hside | hconst
    · left
      simp only [recover, dest, label, hside, Bool.false_eq_true, ite_false]
      exact (cell_mem.mp (nested_levels (Nat.succ_le_succ hst) (m i) (left_mem _ _ _))).1
    · exact Or.inr (hconst _ _)
  have hmono := insertion_mono hg hdate hsub i
  have hfirst := grouped_insert h g m side s S i
  have hlast := grouped_insert h g m side t S i
  omega

theorem grouped_chrono {side : ι → Bool} (hg : Chrono g)
    (hs : (∀ i, side i = false) ∨ (∀ s t, g s = g t)) :
    Chrono (grouped h g m side) := by
  refine ⟨grouped_ok hg side, ?_⟩
  intro s t hst S R hSR
  have hinc (C : Finset ι) :
      grouped h g m side s (C ∪ S) + grouped h g m side t S ≤
        grouped h g m side s S + grouped h g m side t (C ∪ S) := by
    induction C using Finset.induction_on with
    | empty => simp
    | @insert i C _ ih =>
      rw [insert_union]
      have hstep := grouped_step (h := h) (m := m) hg hs hst (C ∪ S) i
      omega
  simpa only [union_eq_left.mpr hSR] using hinc R

/-- Thresholding a masked column selects exactly one group of the layer. -/
theorem grouped_lov (hg : Chrono g) (h : ℕ) (m : ι → ℕ) (side : ι → Bool)
    (d : ℕ) (v : Vec ι) :
    lov (grouped h g m side d) v =
      ∑ k ∈ univ.image (label h m side d),
        lov (g (dest h d k)) (mask (fun i => label h m side d i = k) v) := by
  rw [lov]
  unfold grouped
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hmask (i : ι) : mask (fun j => label h m side d j = k) v i ≤ height v := by
    unfold mask
    split
    · exact le_height v i
    · exact Nat.zero_le _
  rw [lov_range (hg.ok _) hmask]
  refine sum_congr rfl fun j _ => congrArg _ ?_
  ext i
  by_cases hi : label h m side d i = k <;> simp [bunch, mem_layer, mask, hi]

/-- One covering order per occupied depth and key suffices on the original calendar. -/
theorem grouped_lift (hg : Chrono g) {side : ι → Bool} {U : ℕ} {z : ι → ℕ}
    (hz : ∀ i ∈ A, z i < U) :
    paid T g A (fun i => recover h m side (z i) i) ≤ paid U (grouped h g m side) A z := by
  let L := label h m side
  let S := (range U).sigma (fun d => univ.image (L d))
  let dst (p : Σ _ : ℕ, Key) := dest h p.1 p.2
  let W (p : Σ _ : ℕ, Key) := bunch (L p.1) (crew A z p.1) p.2
  have hc (i : ι) (hi : i ∈ A) :
      ∃ p ∈ S, i ∈ W p ∧ dst p = recover h m side (z i) i := by
    refine ⟨⟨z i, L (z i) i⟩, mem_sigma.mpr ⟨mem_range.mpr (hz i hi), ?_⟩, ?_, rfl⟩
    · exact mem_image_of_mem _ (mem_univ i)
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi, rfl⟩, rfl⟩
  refine (paid_cover hg S dst W hc).trans_eq ?_
  exact sum_sigma _ _ _

end
end JRP.Upper
