module

public import SFM.Competitor
public import SFM.SlabReference

/-!
# Assembling a competitor from independently minimized atoms

The residual of an actual lift vanishes on each original prefix, including
the prefix extended by a minimizing part of its next atom. After retaining
only the optional atoms and putting the required atoms in front, the new
marginals telescope against the original prefixes intersected with the
allowed set. One balanced assembly cut then suffices, so the four-corner
inequality controls the whole cost.
-/

@[expose] public section

namespace SFM.Competitor

open Finset Interleave Slab Widths

noncomputable section

variable {α ι : Type*} [DecidableEq α] (A : ι → Finset α)
  {H : Finset α → ℝ} {Z P : Finset α} {l : List ι}

/-- The quotient evaluates whole atoms. -/
def table (H : Finset α → ℝ) (S : Finset ι) : ℝ := H (S.biUnion A)

/-- Before each atom and after selecting its specified part the residual is zero. -/
def TightParts (H : Finset α → ℝ) (Z P : Finset α) : List ι → Prop
  | [] => True
  | i :: l => H P = 0 ∧ H (P ∪ (Z ∩ A i)) = 0 ∧ TightParts H Z (P ∪ A i) l

/-- The ordered atoms are disjoint and enumerate both ground sets. -/
structure Partition [Fintype α] (l : List ι) : Prop where
  nodup : l.Nodup
  listed : ∀ i, i ∈ l
  separate : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  full : cover A l = univ

theorem Partition.pairwise [Fintype α] (hp : Partition A l) :
    l.Pairwise fun i j => Disjoint (A i) (A j) :=
  hp.nodup.pairwise_of_forall_ne fun i _ j _ => hp.separate i j

theorem member_atom (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    {i : ι} {x : α} (hx : x ∈ A i) (S : Finset ι) : x ∈ S.biUnion A ↔ i ∈ S := by
  constructor
  · intro h
    obtain ⟨j, hj, hx'⟩ := mem_biUnion.mp h
    have he : i = j := by_contra fun hij => disjoint_left.mp (ha i j hij) hx hx'
    exact he.symm ▸ hj
  · intro hi
    exact mem_biUnion.mpr ⟨i, hi, hx⟩

variable [DecidableEq ι]

theorem table_submodular (hf : IsSubmodular H)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) : IsSubmodular (table A H) := by
  intro S T
  have he : (S ∩ T).biUnion A = S.biUnion A ∩ T.biUnion A := by
    ext x
    constructor
    · intro h
      obtain ⟨i, hi, hx⟩ := mem_biUnion.mp h
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, (mem_inter.mp hi).1, hx⟩,
        mem_biUnion.mpr ⟨i, (mem_inter.mp hi).2, hx⟩⟩
    · intro h
      obtain ⟨i, hi, hx⟩ := mem_biUnion.mp (mem_inter.mp h).1
      exact mem_biUnion.mpr ⟨i, mem_inter.mpr
        ⟨hi, (member_atom A ha hx T).mp (mem_inter.mp h).2⟩, hx⟩
  unfold table
  rw [union_biUnion, he]
  exact hf _ _

/-! ### Retaining only optional atoms -/

private def active (K : Finset ι) (i : ι) := if i ∈ K then A i else ∅

omit [DecidableEq α] in
private theorem active_subset (K : Finset ι) (i : ι) : active A K i ⊆ A i := by
  unfold active
  split
  · exact Subset.rfl
  · exact empty_subset _

private theorem active_cover (hall : ∀ i, i ∈ l) (K : Finset ι) :
    cover (active A K) l = K.biUnion A := by
  ext x
  rw [Slab.mem_cover_iff, mem_biUnion]
  constructor
  · rintro ⟨i, _, hi⟩
    by_cases hk : i ∈ K
    · exact ⟨i, hk, by simpa [active, hk] using hi⟩
    · simp [active, hk] at hi
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, hall i, by simpa [active, hi] using hx⟩

private theorem active_prefix (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (I U : Finset ι) (P : Finset α) (i : ι) :
    I.biUnion A ∪ ((P ∪ A i) ∩ U.biUnion A) =
      I.biUnion A ∪ (P ∩ U.biUnion A) ∪ active A (U \ I) i := by
  rw [union_inter_distrib_right, ← union_assoc]
  by_cases hu : i ∈ U
  · have hs : A i ⊆ U.biUnion A := fun _ hx => mem_biUnion.mpr ⟨i, hu, hx⟩
    rw [inter_eq_left.mpr hs]
    by_cases hi : i ∈ I
    · have ht : A i ⊆ I.biUnion A := fun _ hx => mem_biUnion.mpr ⟨i, hi, hx⟩
      rw [union_eq_left.mpr (ht.trans subset_union_left)]
      simp [active, hi]
    · simp [active, hu, hi]
  · have hd : Disjoint (A i) (U.biUnion A) :=
      disjoint_left.mpr fun _ hx hy => hu ((member_atom A ha hx U).mp hy)
    rw [disjoint_iff_inter_eq_empty.mp hd]
    simp [active, hu]

/-- Intersect a tight partial prefix with the allowed set. Its cost cannot
exceed the corresponding cost of the full prefix. Adding required atoms
can only decrease the remaining marginal. -/
private theorem clipped_step (hf : IsSubmodular H) (hn : ∀ S, 0 ≤ H S)
    {C T I U : Finset α} (hc : T ⊆ C) (hu : T ⊆ U)
    (hd : Disjoint I T) (ht : H (P ∪ T) = 0) :
    H (I ∪ (P ∩ U) ∪ T) - H (I ∪ (P ∩ U)) ≤ H ((P ∪ C) ∩ U) - H (P ∩ U) := by
  have hm : ((P ∪ C) ∩ U) ∩ (P ∪ T) = (P ∩ U) ∪ T := by
    rw [inter_right_comm, inter_eq_right.mpr (union_subset_union Subset.rfl hc),
      union_inter_distrib_right, inter_eq_left.mpr hu]
  have hsub := hf ((P ∪ C) ∩ U) (P ∪ T)
  rw [hm, ht, add_zero] at hsub
  have hmarg := mass_nonneg hf (P ∩ U) hd
  rw [mass, union_comm (P ∩ U) I] at hmarg
  linarith only [hmarg, hsub, hn (((P ∪ C) ∩ U) ∪ (P ∪ T))]

private theorem clipped_scan (hf : IsSubmodular H) (hn : ∀ S, 0 ≤ H S)
    (ha : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (ht : TightParts A H Z P l)
    (I U : Finset ι) :
    let B := active A (U \ I)
    scan B (selectedPrice B H Z) (I.biUnion A ∪ (P ∩ U.biUnion A)) l ≤
      H ((P ∪ cover A l) ∩ U.biUnion A) - H (P ∩ U.biUnion A) := by
  dsimp only
  induction l generalizing P with
  | nil => simp [scan, cover]
  | cons i l ih =>
    rw [TightParts] at ht
    let T := Z ∩ active A (U \ I) i
    have htight : H (P ∪ T) = 0 := by
      by_cases hi : i ∈ U \ I
      · simpa only [T, active, ite_eq_left hi] using ht.2.1
      · simpa [T, active, hi] using ht.1
    have htmem {x : α} (hx : x ∈ T) : x ∈ U.biUnion A ∧ x ∉ I.biUnion A := by
      have hm := (mem_inter.mp hx).2
      by_cases hi : i ∈ U \ I
      · rw [active, ite_eq_left hi] at hm
        rw [member_atom A ha hm, member_atom A ha hm]
        exact mem_sdiff.mp hi
      · simp [active, hi] at hm
    have hstep := clipped_step hf hn
      (inter_subset_right.trans (active_subset A (U \ I) i))
      (show T ⊆ U.biUnion A from fun _ hx => (htmem hx).1)
      (show Disjoint (I.biUnion A) T from disjoint_left.mpr fun _ hx hy => (htmem hy).2 hx)
      htight
    rw [scan, selectedPrice, ← active_prefix A ha, cover, ← union_assoc]
    exact (add_le_add hstep (ih ht.2.2)).trans_eq (sub_add_sub_cancel' _ _ _)

/-! ### An assembly cut in the original quotient -/

private theorem cut_parts (hall : ∀ i, i ∈ l) {K : Finset ι} {S T : Finset α}
    (hc : Cut (active A K) l S T) :
    ∃ F ⊆ K, F.biUnion A = S ∧ (K \ F).biUnion A = T := by
  let F := K.filter fun i => A i ⊆ S
  have hwhole : S ∪ T = K.biUnion A := hc.whole.trans (active_cover A hall K)
  have hside (i : ι) (hi : i ∈ K) : A i ⊆ S ∨ A i ⊆ T := by
    simpa [active, hi] using hc.atoms i (hall i)
  refine ⟨F, filter_subset _ _, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · exact biUnion_subset.mpr fun _ hi => (mem_filter.mp hi).2
  · intro x hx
    obtain ⟨i, hi, hx'⟩ := mem_biUnion.mp (hwhole ▸ mem_union_left T hx)
    have hs := (hside i hi).resolve_right fun h => disjoint_left.mp hc.disjoint hx (h hx')
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi, hs⟩, hx'⟩
  · apply biUnion_subset.mpr
    intro i hi
    obtain ⟨hik, hif⟩ := mem_sdiff.mp hi
    exact (hside i hik).resolve_left fun h => hif (mem_filter.mpr ⟨hik, h⟩)
  · intro x hx
    obtain ⟨i, hi, hx'⟩ := mem_biUnion.mp (hwhole ▸ mem_union_right S hx)
    have hf : i ∉ F := fun h => disjoint_left.mp hc.disjoint ((mem_filter.mp h).2 hx') hx
    exact mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨hi, hf⟩, hx'⟩

variable [Fintype α] [Fintype ι]

/-- A single four-corner bound pays for all partial atoms and both endpoints.
No division by the number of optional atoms is used. -/
theorem assembly_bound (hp : Partition A l) (hf : IsSubmodular H) (hn : ∀ S, 0 ≤ H S)
    (h0 : H ∅ = 0) (ht : TightParts A H Z ∅ l) {d : ℕ} (hlen : l.length ≤ 2 ^ d)
    {I U : Finset ι} (hi : I ⊆ U) :
    H (I.biUnion A ∪ (Z ∩ U.biUnion A)) ≤
      4 * ((d : ℝ) + 1) * meanOn (table A H) I U := by
  let B := active A (U \ I)
  have hb : l.Pairwise fun i j => Disjoint (B i) (B j) :=
    (hp.pairwise A).imp fun h => h.mono (active_subset A _ _) (active_subset A _ _)
  obtain ⟨S, T, hc, hslack⟩ := assembly_witness B hf Z (I.biUnion A) d hlen hb
  have hcov : I.biUnion A ∪ cover B l = U.biUnion A := by
    rw [active_cover A hp.listed, ← union_biUnion, union_sdiff_of_subset hi]
  have hsel : I.biUnion A ∪ (Z ∩ cover B l) = I.biUnion A ∪ (Z ∩ U.biUnion A) := by
    rw [← hcov, inter_union_distrib_left, ← union_assoc, union_eq_left.mpr inter_subset_right]
  have hscan := clipped_scan A hf hn hp.separate ht I U
  rw [empty_inter, union_empty, empty_union, hp.full, univ_inter, h0, sub_zero] at hscan
  have htall : I.biUnion A ∪ S ∪ T = U.biUnion A := by rw [union_assoc, hc.whole, hcov]
  rw [localSlack, hsel, mass, htall] at hslack
  obtain ⟨F, hfk, hfs, hft⟩ := cut_parts A hp.listed hc
  have hy : I ∪ F ⊆ U := union_subset hi (hfk.trans sdiff_subset)
  have hbar : U \ (I ∪ F) = (U \ I) \ F := by
    ext i
    simp [and_assoc]
  have hfour := four_corners (table_submodular A hf hp.separate) subset_union_left hy
  unfold table at hfour
  rw [hbar, union_biUnion, hfs, union_biUnion, hft] at hfour
  change _ ≤ 4 * meanOn (table A H) I U at hfour
  change scan B (selectedPrice B H Z) (I.biUnion A) l ≤ H (U.biUnion A) at hscan
  have hbase : H (I.biUnion A) + H (U.biUnion A) ≤ 4 * meanOn (table A H) I U := by
    linarith only [hfour, hn (I.biUnion A ∪ S), hn (I.biUnion A ∪ T)]
  have hmass : H (I.biUnion A ∪ S) + H (I.biUnion A ∪ T) -
      H (I.biUnion A) - H (U.biUnion A) ≤ 4 * meanOn (table A H) I U := by
    linarith only [hfour, hn (I.biUnion A), hn (U.biUnion A)]
  linarith only [hscan, hslack, hbase, mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg d)]

end
end SFM.Competitor
