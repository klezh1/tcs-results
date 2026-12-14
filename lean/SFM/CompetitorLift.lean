module

public import SFM.CompetitorAssembly

/-!
# Canonical atom prices and the competitor

The canonical sign bases in an arbitrary order give both the quotient
greedy prices and a simultaneous choice of tight parts. The same choice
works at every threshold. A zero price need not decide membership.
-/

@[expose] public section

namespace SFM.Competitor

open Finset Interleave Slab SignBase Widths

noncomputable section

variable {α ι β : Type*} [DecidableEq α] (A : ι → Finset α)
  {f H : Finset α → ℝ} {b : α → ℝ} {P Z : Finset α} {l : List ι}

/-- The prices on the chosen part are nonpositive and those on its
complement inside the atom are nonnegative. -/
def Signs (b : α → ℝ) (Z C : Finset α) : Prop :=
  ∀ x ∈ C, (x ∈ Z → b x ≤ 0) ∧ (x ∉ Z → 0 ≤ b x)

private theorem tight_congr {Z' : Finset α} (ht : TightParts A H Z P l)
    (he : ∀ x ∈ cover A l, x ∈ Z' ↔ x ∈ Z) : TightParts A H Z' P l := by
  induction l generalizing P with
  | nil => trivial
  | cons i l ih =>
    rw [TightParts] at ht ⊢
    have heq : Z' ∩ A i = Z ∩ A i := by
      ext x
      by_cases hx : x ∈ A i
      · simp [hx, he x (mem_union_left _ hx)]
      · simp [hx]
    rw [heq]
    exact ⟨ht.1, ht.2.1, ih ht.2.2 (fun x hx => he x (mem_union_right _ hx))⟩

section Parts

variable [LinearOrder β] (r : α ↪ β)

private theorem atom_part (hf : IsSubmodular f) {C : Finset α}
    (hb : ∀ x : C, b x = atomBase r f P C x)
    (hd : Disjoint P C) (hp : Widths.residual f b P = 0) :
    ∃ W ⊆ C, Widths.residual f b (P ∪ W) = 0 ∧ Signs b W C := by
  let R := (inclusion C).trans r
  have hm := minor_submodular (inclusion C) hf P
  obtain ⟨T, ht⟩ := exists_minimizer (minor (inclusion C) f P)
  let W := T.map (inclusion C)
  have hw : W ⊆ C := map_inclusion_subset C T
  have hsum : ∑ x ∈ W, b x = f (P ∪ W) - f P := by
    have he := canonical_tight R hm (minor_empty _ _ _) ht
    exact (sum_subtype_map_embedding (s := T) (fun x _ => hb x)).trans he
  refine ⟨W, hw, ?_, ?_⟩
  · rw [Widths.residual, sum_union (hd.mono_right hw), hsum]
    unfold Widths.residual at hp
    linarith only [hp]
  · intro x hx
    let y : C := ⟨x, hx⟩
    have he : x ∈ W ↔ y ∈ T := mem_map' (inclusion C) (a := y) (s := T)
    rw [he, show b x = canonical R (minor (inclusion C) f P) y from hb y]
    exact ⟨canonical_nonpos R hm ht, canonical_nonneg R hm ht⟩

private theorem parts_from (hf : IsSubmodular f) (hb : IsLift A r f b P l)
    (hp : Widths.residual f b P = 0) (hd : Disjoint P (cover A l))
    (hl : l.Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ Z ⊆ cover A l, TightParts A (Widths.residual f b) Z P l ∧ Signs b Z (cover A l) := by
  induction l generalizing P with
  | nil => exact ⟨∅, Subset.rfl, trivial, by simp [Signs, cover]⟩
  | cons i l ih =>
    rw [IsLift] at hb
    rw [cover, disjoint_union_right] at hd
    obtain ⟨hi, hl⟩ := List.pairwise_cons.mp hl
    have hdis := head_disjoint A hi
    have hp' : Widths.residual f b (P ∪ A i) = 0 := by
      rw [Widths.residual, sum_union hd.1, atomBase_total r hf _ _ hb.1]
      unfold Widths.residual at hp
      linarith only [hp]
    obtain ⟨W, hw, htw, hsw⟩ := atom_part r hf hb.1 hd.1 hp
    obtain ⟨Y, hy, hty, hsy⟩ := ih hb.2 hp' (disjoint_union_left.mpr ⟨hd.2, hdis⟩) hl
    have htail (x : α) (hx : x ∈ cover A l) : x ∈ W ∪ Y ↔ x ∈ Y := by
      simp [disjoint_left.mp (hdis.mono_left hw).symm hx]
    have hhead (x : α) (hx : x ∈ A i) : x ∈ W ∪ Y ↔ x ∈ W := by
      simp [disjoint_left.mp (hdis.mono_right hy) hx]
    have heq : (W ∪ Y) ∩ A i = W := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hw,
        disjoint_iff_inter_eq_empty.mp (hdis.mono_right hy).symm, union_empty]
    refine ⟨W ∪ Y, union_subset_union hw hy, ?_, ?_⟩
    · rw [TightParts, heq]
      exact ⟨hp, htw, tight_congr A hty htail⟩
    · intro x hx
      rcases mem_union.mp hx with h | h
      · rw [hhead x h]
        exact hsw x h
      · rw [htail x h]
        exact hsy x h

/-- The signs and all tight-prefix conditions follow from the actual lift. -/
theorem exists_parts [Fintype α] (hp : Partition A l) (hf : IsSubmodular f)
    (h0 : f ∅ = 0) (hb : IsLift A r f b ∅ l) :
    ∃ Z, TightParts A (Widths.residual f b) Z ∅ l ∧ Signs b Z univ := by
  obtain ⟨Z, _, ht, hs⟩ := parts_from A r hf hb (by simp [Widths.residual, h0])
    (disjoint_empty_left _) (hp.pairwise A)
  rw [hp.full] at hs
  exact ⟨Z, ht, hs⟩

end Parts

/-! ### The quotient prices -/

def totals (b : α → ℝ) (i : ι) := ∑ x ∈ A i, b x

variable [Fintype α]

theorem table_residual (hp : Partition A l) (f : Finset α → ℝ) (b : α → ℝ) :
    table A (Widths.residual f b) = Widths.residual (table A f) (totals A b) := by
  funext S
  have hd : (S : Set ι).PairwiseDisjoint A := fun i _ j _ hij => hp.separate i j hij
  rw [table, Widths.residual, sum_biUnion hd]
  rfl

/-- An owner exists even when the ground set is empty. -/
theorem Partition.exists_owner (hp : Partition A l) :
    ∃ k : α → ι, ∀ i, ∀ x ∈ A i, k x = i := by
  have hall (x : α) : ∃ i, x ∈ A i := by
    obtain ⟨i, _, hx⟩ := (Slab.mem_cover_iff A l x).mp (hp.full.symm ▸ mem_univ x)
    exact ⟨i, hx⟩
  choose k hk using hall
  exact ⟨k, fun i x hx => by_contra fun h => disjoint_left.mp (hp.separate _ _ h) (hk x) hx⟩

variable [Fintype ι] [DecidableEq ι]

/-- Any permutation of the reference layout is an admissible atom order. -/
theorem partition_of_perm {σ : Type*} (D : Layout α ι σ) (hl : l.Perm D.order) :
    Partition D.A l := by
  have hall (i : ι) : i ∈ D.order := List.mem_toFinset.mp (D.all.symm ▸ mem_univ i)
  refine ⟨hl.nodup_iff.mpr D.nodup, fun i => hl.mem_iff.mpr (hall i), ?_, ?_⟩
  · intro i j hij
    obtain ⟨a, ha⟩ := List.get_of_mem (hall i)
    obtain ⟨b, hb⟩ := List.get_of_mem (hall j)
    rw [← ha, ← hb]
    rcases lt_trichotomy a b with h | h | h
    · exact D.disjoint.rel_get_of_lt h
    · exact False.elim (hij (ha.symm.trans (h ▸ hb)))
    · exact (D.disjoint.rel_get_of_lt h).symm
  · rw [← D.full]
    ext x
    simp only [Slab.mem_cover_iff, hl.mem_iff]

theorem Partition.sum_atoms (hp : Partition A l) (g : α → ℝ) :
    (∑ x, g x) = ∑ i, ∑ x ∈ A i, g x := by
  have hall : l.toFinset = univ := by ext i; simp [hp.listed i]
  simpa only [hp.full, hall] using sum_cover A l hp.nodup (hp.pairwise A) g

omit [DecidableEq ι] in
theorem table_isBase (hp : Partition A l) (hb : IsBase f b) :
    IsBase (table A f) (totals A b) := by
  have hn (S : Finset ι) : 0 ≤ Widths.residual (table A f) (totals A b) S := by
    rw [← table_residual A hp]
    exact residual_nonneg hb _
  refine ⟨fun S => sub_nonneg.mp (hn S), ?_⟩
  have hfull : univ.biUnion A = univ := by
    rw [← hp.full]
    ext x
    simp [Slab.mem_cover_iff, hp.listed]
  have he := residual_univ hb
  rw [← hfull] at he
  change table A (Widths.residual f b) univ = 0 at he
  rw [table_residual A hp] at he
  exact (sub_eq_zero.mp he).symm

/-- If the order lists the atoms in increasing rank, the quotient prices are
precisely the greedy vector of that rank. -/
theorem ordered_totals {γ : Type*} [LinearOrder β] [LinearOrder γ] (r : α ↪ β) (s : ι ↪ γ)
    (hp : Partition A l) (hf : IsSubmodular f) (hb : IsLift A r f b ∅ l)
    (hs : l.Pairwise fun i j => s i < s j) :
    totals A b = greedyOn s (table A f) univ := by
  funext i
  obtain ⟨a, c, he⟩ := List.append_of_mem (hp.listed i)
  rw [he, List.pairwise_append, List.pairwise_cons] at hs
  rw [he, lift_append, empty_union, IsLift] at hb
  have hprev : (univ.filter fun j => s j < s i) = a.toFinset := by
    ext j
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]
    constructor
    · intro hji
      have hj := hp.listed j
      rw [he, List.mem_append, List.mem_cons] at hj
      rcases hj with hj | rfl | hj
      · exact hj
      · exact False.elim (lt_irrefl _ hji)
      · exact False.elim (hji.not_ge (hs.2.1.1 j hj).le)
    · exact fun hj => hs.2.2 j hj i List.mem_cons_self
  have hc : a.toFinset.biUnion A = cover A a := by
    ext x
    simp [Slab.mem_cover_iff]
  rw [greedyOn, hprev, table, table, biUnion_insert, hc, union_comm (A i)]
  exact atomBase_total r hf _ _ hb.2.1

end
end SFM.Competitor
