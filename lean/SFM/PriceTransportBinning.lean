module

public import SFM.PriceTransportInstall
public import SFM.BaseFieldLocal
public import SFM.RepairJournal

/-!
# Charging the count sort across the whole mesh

Optimizing the count inside exact score ties only lowers aggregate
mask residual. The plain bins form a chain of tight intervals for
the resulting order. Thus summing the binned charges never incurs
a factor equal to the number of bins.
-/

@[expose] public section
namespace SFM.PriceTransport.Binning
open Finset SignBase CountSort Widths Greedy Intervals Repair MeasuredSample
open scoped Classical
noncomputable section

variable {ι β Z : Type} [Fintype ι] [DecidableEq ι] [Fintype Z]
    [LinearOrder β] (w : ι ↪ β) (site : ι → ℕ) (M : Z → Finset ι)
    {f : Table ι}

theorem within_ties (hf : IsSubmodular f) (he : f ∅ = 0) :
    energy M f (greedyOn (sorted (sorted w (count M)) site) f univ) ≤
      energy M f (greedyOn (sorted w site) f univ) := by
  let y := greedyOn (sorted w site) f univ
  let w' := sorted (sorted w (count M)) site
  let z := greedyOn w' f univ
  let m : ℝ := Fintype.card Z
  let s := fun i => (site i : ℝ)
  have hs {γ : Type} [LinearOrder γ] (u : ι ↪ γ) (i j : ι)
      (h : sorted u site i < sorted u site j) : s j ≤ s i :=
    Nat.cast_le.mpr (((sorted_lt _ _ _ _).mp h).elim le_of_lt (fun h => h.1.ge))
  have ht : ∑ i, s i * y i = ∑ i, s i * z i :=
    (greedyOn_attains _ he s (hs w)).symm.trans (greedyOn_attains _ he s (hs _))
  let a (i : ι) := m * s i + (count M i : ℝ)
  have ha (i j) (h : w' i < w' j) : a j ≤ a i := by
    rcases (sorted_lt _ _ _ _).mp h with hij|⟨hij,hr⟩
    · have hi : s j + 1 ≤ s i := by
        unfold s
        exact_mod_cast (show site j + 1 ≤ site i from hij)
      have hm : 0 ≤ m := Nat.cast_nonneg _
      have hj : (count M j : ℝ) ≤ m := Nat.cast_le.mpr (count_bound M j)
      unfold a
      linarith only [mul_le_mul_of_nonneg_left hi hm,hj,Nat.cast_nonneg (α := ℝ) (count M i)]
    · have hn : count M j ≤ count M i :=
        ((sorted_lt _ _ _ _).mp hr).elim le_of_lt (fun h => h.1.ge)
      unfold a s
      rw [hij]
      exact add_le_add le_rfl (Nat.cast_le.mpr hn)
  have h := (dot_le_lovasz (isBase_greedyOn (sorted w site) hf he) a).trans_eq
    (greedyOn_attains w' he a ha)
  change (∑ i, a i * y i) ≤ ∑ i, a i * z i at h
  simp only [a, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ht] at h
  rw [energy_eq, energy_eq]
  exact sub_le_sub_left (le_of_add_le_add_left h) _

variable {k : ι → ℕ} {τ : ℕ → Type} [∀ b, Fintype (τ b)]
    [∀ b, DecidableEq (τ b)] {e : ∀ b, τ b ↪ ι}
    (he : ∀ b i, (∃ j, e b j = i) ↔ k i = b)

include he

omit [Fintype ι] [DecidableEq ι] [∀ b, DecidableEq (τ b)] in
theorem member (b : ℕ) (i : ι) : i ∈ univ.map (e b) ↔ k i = b := by
  simpa only [mem_map,mem_univ,true_and] using he b i

omit [∀ b, DecidableEq (τ b)] in
theorem end_member (b : ℕ) (i : ι) :
    i ∈ earlier k b ∪ univ.map (e b) ↔ b ≤ k i := by
  rw [mem_union, member he,earlier,mem_filter]
  simp only [mem_univ,true_and]
  omega

omit [∀ b, DecidableEq (τ b)] in
theorem chain :
    Chain (τ := fun b : ℕᵒᵈ => τ b.ofDual) (fun b => earlier k b.ofDual) (fun b => e b.ofDual) := by
  constructor
  · intro b
    apply disjoint_left.mpr
    intro i hi hi'
    exact ((mem_filter.mp hi).2.ne ((member he _ _).mp hi').symm)
  · intro a b hab i hi
    have ha := (end_member he _ i).mp hi
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (show b.ofDual < a.ofDual from hab) ha⟩

variable {r : ι ↪ β} (hk : ∀ i j, r i < r j → k j ≤ k i)
include hk

omit [∀ b, DecidableEq (τ b)] in
theorem consecutive :
    Consecutive (τ := fun b : ℕᵒᵈ => τ b.ofDual) r
      (fun b => earlier k b.ofDual) (fun b => e b.ofDual) := by
  intro b
  constructor
  · intro i hi j hj
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 (hk j i hj)⟩
  · intro i hi j hj
    exact (end_member he _ _).mpr (((end_member he _ _).mp hi).trans (hk j i hj))

theorem local_budget (hf : IsSubmodular f) (h0 : f ∅ = 0) (S : Finset ℕ) :
    ∑ b ∈ S, energy (project (e b) ∘ M) (minor (e b) f (earlier k b))
      (greedyOn r f univ ∘ e b) ≤ energy M f (greedyOn r f univ) := by
  have h := local_energy hf h0 (isBase_greedyOn r hf h0) (chain he)
    (greedy_tight h0 r (consecutive he hk)) (S.map OrderDual.toDual.toEmbedding) M
  rw [sum_map] at h
  exact h

theorem minor_price {b : ℕ} {γ : Type} [LinearOrder γ] (u : τ b ↪ γ)
    (hu : ∀ i j, u i < u j ↔ r (e b i) < r (e b j)) (i : τ b) :
    greedyOn u (minor (e b) f (earlier k b)) univ i = greedyOn r f univ (e b i) := by
  let U := univ.filter fun j => u j < u i
  have hi := (he b (e b i)).mp ⟨i,rfl⟩
  have hU : earlier k b ∪ U.map (e b) = univ.filter (fun j => r j < r (e b i)) := by
    ext a
    simp only [mem_union, earlier, mem_filter,mem_univ,true_and,mem_map,U]
    constructor
    · rintro (ha|⟨j,hj,rfl⟩)
      · by_contra! h
        rcases h.eq_or_lt with h|h
        · have he' := r.injective h
          exact ha.ne (he'.symm ▸ hi.symm)
        · exact ha.not_ge ((hk _ _ h).trans_eq hi)
      · exact (hu _ _).mp hj
    · intro h
      rcases ((hk _ _ h).trans' hi.ge).eq_or_lt with h'|h'
      · obtain ⟨j,rfl⟩ := (he _ _).mpr h'.symm
        exact Or.inr ⟨j,(hu _ _).mpr h,rfl⟩
      · exact Or.inl h'
  change (f (earlier k b ∪ (insert i U).map (e b)) - _) - (f (earlier k b ∪ U.map (e b)) - _) = _
  rw [map_insert,union_insert,hU]
  unfold greedyOn
  ring

end
end SFM.PriceTransport.Binning
