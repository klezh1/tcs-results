module

public import SFM.CompetitorLift

/-!
# Integrating the shifted competitor

All thresholds use the same finite refinement by the lower and upper
endpoints. This covers exact ties, also at zero and one. The only input
about transport or ordering in the final inequality is a bound on the
quotient loss for each endpoint choice.
-/

@[expose] public section

namespace SFM.Competitor

open Finset Interleave Slab Widths Lovasz SignBase

noncomputable section

variable {α ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- Each atom chooses its upper or lower endpoint. -/
def endpoint (a u : ι → ℝ) (R : Finset ι) (i : ι) := if i ∈ R then u i else a i

omit [Fintype ι] in
theorem shifted_endpoint (a u v : ι → ℝ) (R : Finset ι) :
    endpoint (a + v) (u + v) R = endpoint a u R + v := by
  funext i
  by_cases hi : i ∈ R <;> simp [endpoint, hi]

theorem endpoint_cut {a u : ι → ℝ} (hau : ∀ i, a i ≤ u i) (R : Finset ι) (t : ℝ) :
    upperSet (endpoint a u R) t = upperSet a t ∪ (upperSet u t ∩ R) := by
  ext i
  by_cases hi : i ∈ R
  · simp only [mem_upperSet, endpoint, mem_union, mem_inter, hi, and_true, ↓reduceIte]
    exact ⟨Or.inr, fun h => h.elim (fun ht => ht.trans (hau i)) id⟩
  · simp [endpoint, hi]

omit [Fintype ι] in
private theorem endpoint_grid {a u : ι → ℝ} {T : Finset ℝ}
    (ha : ∀ i, a i ∈ T) (hu : ∀ i, u i ∈ T) (R : Finset ι) (i : ι) :
    endpoint a u R i ∈ T := by
  unfold endpoint
  split
  · exact hu i
  · exact ha i

private theorem mean_layers {h : Finset ι → ℝ} (h0 : h ∅ = 0)
    {a u : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hau : ∀ i, a i ≤ u i)
    {T : Finset ℝ} (ht : 0 ∈ T) (hta : ∀ i, a i ∈ T) (htu : ∀ i, u i ∈ T)
    {L : ℝ} (hbound : ∀ R, lovasz h (endpoint a u R) ≤ L) :
    ∑ t ∈ T with 0 < t, levelGap T t * meanOn h (upperSet a t) (upperSet u t) ≤ L := by
  have hcol (R : Finset ι) :
      ∑ t ∈ T with 0 < t, levelGap T t * h (upperSet a t ∪ (upperSet u t ∩ R)) ≤ L := by
    have hp (i : ι) : 0 ≤ endpoint a u R i := by
      unfold endpoint
      split
      · exact (ha i).trans (hau i)
      · exact ha i
    have hR := hbound R
    rw [common_levels h0 _ T ht hp (endpoint_grid hta htu R), zero_mul, zero_add] at hR
    simpa only [endpoint_cut hau] using hR
  have hn : (0 : ℝ) < Fintype.card (Finset ι) := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ = (∑ R : Finset ι, ∑ t ∈ T with 0 < t,
        levelGap T t * h (upperSet a t ∪ (upperSet u t ∩ R))) / (Fintype.card (Finset ι) : ℝ) := by
      rw [sum_comm (s := (univ : Finset (Finset ι))), div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun t _ => ?_
      rw [meanOn, div_eq_mul_inv, ← mul_assoc, mul_sum]
    _ ≤ L := by
      apply (div_le_iff₀ hn).mpr
      rw [mul_comm]
      simpa only [sum_const, card_univ, nsmul_eq_mul] using
        sum_le_sum (s := univ) (fun R _ => hcol R)

/-! ### The selected individual scores -/

variable [Fintype α] [DecidableEq α] (A : ι → Finset α)
  {l : List ι} {k : α → ι} {Z : Finset α} {a u : ι → ℝ}
  {H f : Finset α → ℝ} {b : α → ℝ} {d : ℕ} {L : ℝ}

/-- A selected individual uses the upper endpoint of its own atom. -/
def individual (k : α → ι) (Z : Finset α) (a u : ι → ℝ) (x : α) :=
  if x ∈ Z then u (k x) else a (k x)

omit [DecidableEq ι] in
theorem individual_cut (hp : Partition A l) (hk : ∀ i, ∀ x ∈ A i, k x = i)
    (hau : ∀ i, a i ≤ u i) (Z : Finset α) (t : ℝ) :
    upperSet (individual k Z a u) t =
      (upperSet a t).biUnion A ∪ (Z ∩ (upperSet u t).biUnion A) := by
  ext x
  obtain ⟨i, _, hx⟩ := (Slab.mem_cover_iff A l x).mp (hp.full.symm ▸ mem_univ x)
  rw [mem_union, mem_inter, member_atom A hp.separate hx, member_atom A hp.separate hx,
    mem_upperSet, mem_upperSet, mem_upperSet, individual, hk i x hx]
  by_cases hz : x ∈ Z
  · simp only [hz, ↓reduceIte, true_and]
    exact ⟨Or.inr, fun h => h.elim (fun ht => ht.trans (hau i)) id⟩
  · simp [hz]

/-- Integrate the assembly inequality using only the two sets of endpoint
scores as threshold levels, even though the masks range over the whole cube. -/
theorem integrated_bound (hp : Partition A l) (hf : IsSubmodular H) (hn : ∀ S, 0 ≤ H S)
    (h0 : H ∅ = 0) (ht : TightParts A H Z ∅ l) (hlen : l.length ≤ 2 ^ d)
    (hk : ∀ i, ∀ x ∈ A i, k x = i) (ha : ∀ i, 0 ≤ a i) (hau : ∀ i, a i ≤ u i)
    (hbound : ∀ R, lovasz (table A H) (endpoint a u R) ≤ L) :
    lovasz H (individual k Z a u) ≤ 4 * ((d : ℝ) + 1) * L := by
  let T := insert 0 (levels a ∪ levels u)
  have ht0 : 0 ∈ T := mem_insert_self _ _
  have hta (i : ι) : a i ∈ T := mem_insert_of_mem (mem_union_left _ (mem_levels a i))
  have htu (i : ι) : u i ∈ T := mem_insert_of_mem (mem_union_right _ (mem_levels u i))
  have hgrid (x : α) : individual k Z a u x ∈ T := by
    unfold individual
    split
    · exact htu _
    · exact hta _
  have hnn (x : α) : 0 ≤ individual k Z a u x := by
    unfold individual
    split
    · exact (ha _).trans (hau _)
    · exact ha _
  have hm := mean_layers (h := table A H) (by simp [table, h0]) ha hau ht0 hta htu hbound
  have hpos : (0 : ℝ) ≤ 4 * ((d : ℝ) + 1) := by positivity
  rw [common_levels h0 _ T ht0 hnn hgrid, zero_mul, zero_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hpos)
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  have hi : upperSet a t ⊆ upperSet u t := fun i h =>
    (mem_upperSet _ _ _).mpr (((mem_upperSet _ _ _).mp h).trans (hau i))
  rw [individual_cut A hp hk hau, mul_left_comm (4 * ((d : ℝ) + 1))]
  exact mul_le_mul_of_nonneg_left (assembly_bound A hp hf hn h0 ht hlen hi) (levelGap_nonneg _ _)

private theorem linear_bound (hp : Partition A l) (hk : ∀ i, ∀ x ∈ A i, k x = i)
    (hs : Signs b Z univ) (c : α → ℝ) (v : ι → ℝ)
    (hspan : ∀ i, ∀ x ∈ A i, a i ≤ c x ∧ c x ≤ u i) :
    (∑ x, individual k Z (a + v) (u + v) x * b x) ≤
      (∑ x, b x * c x) + ∑ i, totals A b i * v i := by
  rw [hp.sum_atoms A, hp.sum_atoms A (fun x => b x * c x), ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [totals, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [individual, hk i x hx, Pi.add_apply, Pi.add_apply]
  split
  next h =>
    linarith only [mul_le_mul_of_nonpos_left (hspan i x hx).2 ((hs x (mem_univ _)).1 h)]
  next h =>
    linarith only [mul_le_mul_of_nonneg_left (hspan i x hx).1 ((hs x (mem_univ _)).2 h)]

variable [LinearOrder β] (r : α ↪ β)

/-- A single score vector represents the competitor at all thresholds.
The price and loss bounds are on the original table and its quotient. -/
theorem bounded_candidate (hp : Partition A l) (hf : IsSubmodular f) (h0 : f ∅ = 0)
    (hb : IsLift A r f b ∅ l) (hlen : l.length ≤ 2 ^ d) (c : α → ℝ) (v : ι → ℝ)
    (hau : ∀ i, a i ≤ u i) (hspan : ∀ i, ∀ x ∈ A i, a i ≤ c x ∧ c x ≤ u i)
    (ha : ∀ i, 0 ≤ a i + v i)
    (hbound : ∀ R, Transport.loss (table A f) (endpoint a u R + v) (totals A b) ≤ L) :
    ∃ z : α → ℝ, (∀ i, ∀ x ∈ A i, a i + v i ≤ z x ∧ z x ≤ u i + v i) ∧
      lovasz f z ≤ (∑ x, b x * c x) + (∑ i, totals A b i * v i) + 4 * ((d : ℝ) + 1) * L := by
  obtain ⟨Z, ht, hs⟩ := exists_parts A r hp hf h0 hb
  obtain ⟨k, hk⟩ := hp.exists_owner A
  have hbase := lift_isBase A r hf h0 (hp.pairwise A) hp.full hb
  have hau' (i : ι) : (a + v) i ≤ (u + v) i := add_le_add (hau i) le_rfl
  have he (R : Finset ι) :
      lovasz (table A (Widths.residual f b)) (endpoint (a + v) (u + v) R) ≤ L := by
    rw [shifted_endpoint, table_residual A hp, lovasz_residual]
    exact hbound R
  have hcost := integrated_bound A (a := a + v) (u := u + v) hp
    (submodular_residual hf b) (residual_nonneg hbase)
    (by simp [Widths.residual, h0]) ht hlen hk ha hau' he
  rw [lovasz_residual] at hcost
  refine ⟨individual k Z (a + v) (u + v), ?_, ?_⟩
  · intro i x hx
    rw [individual, hk i x hx]
    split
    · exact ⟨hau' i, le_rfl⟩
    · exact ⟨le_rfl, hau' i⟩
  · linarith only [hcost, linear_bound A hp hk hs c v hspan]

/-- The shifted-threshold estimate, conditional on a uniform endpoint loss
bound. No additional error or atom count enters the averaging step. -/
theorem shifted (hp : Partition A l) (hf : IsSubmodular f) (h0 : f ∅ = 0)
    (hb : IsLift A r f b ∅ l) (hlen : l.length ≤ 2 ^ d) (c : α → ℝ) (v : ι → ℝ)
    (hau : ∀ i, a i ≤ u i) (hspan : ∀ i, ∀ x ∈ A i, a i ≤ c x ∧ c x ≤ u i)
    (ha : ∀ i, 0 ≤ a i + v i) (hu : ∀ i, u i + v i ≤ 1)
    (hbound : ∀ R, Transport.loss (table A f) (endpoint a u R + v) (totals A b) ≤ L) :
    minValue f ≤ (∑ x, b x * c x) + (∑ i, totals A b i * v i) + 4 * ((d : ℝ) + 1) * L := by
  obtain ⟨z, hz, hcost⟩ := bounded_candidate A r hp hf h0 hb hlen c v hau hspan ha hbound
  have hz01 (x : α) : 0 ≤ z x ∧ z x ≤ 1 := by
    obtain ⟨i, _, hx⟩ := (Slab.mem_cover_iff A l x).mp (hp.full.symm ▸ mem_univ x)
    exact ⟨(ha i).trans (hz i x hx).1, (hz i x hx).2.trans (hu i)⟩
  obtain ⟨X, hX⟩ := exists_minimizer f
  rw [minValue_eq hX]
  exact (sub_nonneg.mp (Posterior.regret_nonneg h0 (fun x => (hz01 x).1)
    (fun x => (hz01 x).2) hX)).trans hcost

end
end SFM.Competitor
