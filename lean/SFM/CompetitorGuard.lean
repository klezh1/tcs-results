module

public import SFM.CompetitorShift

/-!
# Endpoint savings in the unshifted competitor

A guarded endpoint is a prefix that is realized on a threshold interval
of length twice the clearance. At most two recorded intervals cover any
one threshold, allowing two slabs to share a boundary. We refine the
finite threshold sum at the guard endpoints to retain the exact credit.
-/

@[expose] public section

namespace SFM.Competitor

open Finset Slab Widths Lovasz SignBase

noncomputable section

variable {α ι κ β σ : Type*} [Fintype κ]

/-- Clearance is measured on the true atom endpoints. The intervals are
open at the lower end to match the weak inequality in the upper cut. -/
structure Guards (A : ι → Finset α) (a u : ι → ℝ) (E : κ → Finset α)
    (m : κ → ℝ) (g : ℝ) : Prop where
  nonneg : 0 ≤ g
  start : ∀ e, 0 ≤ m e - g
  stop : ∀ e, m e + g ≤ 1
  overlap : ∀ t, (univ.filter fun e => m e - g < t ∧ t ≤ m e + g).card ≤ 2
  inside : ∀ e i, ∀ x ∈ A i, x ∈ E e → m e + g ≤ a i
  outside : ∀ e i, ∀ x ∈ A i, x ∉ E e → u i ≤ m e - g

variable [Fintype α] [DecidableEq α]
  {A : ι → Finset α} {l : List ι} {a u : ι → ℝ} {E : κ → Finset α}
  {m : κ → ℝ} {g U : ℝ} {z : α → ℝ} {f : Finset α → ℝ}

theorem Guards.realized (hg : Guards A a u E m g) (hp : Partition A l)
    (hz : ∀ i, ∀ x ∈ A i, a i ≤ z x ∧ z x ≤ u i)
    (e : κ) (t : ℝ) (ht : m e - g < t ∧ t ≤ m e + g) :
    upperSet z t = E e := by
  ext x
  obtain ⟨i, _, hx⟩ := (Slab.mem_cover_iff A l x).mp (hp.full.symm ▸ mem_univ x)
  rw [mem_upperSet]
  constructor
  · intro h
    exact by_contra fun he => ht.1.not_ge (h.trans ((hz i x hx).2.trans (hg.outside e i x hx he)))
  · exact fun he => ht.2.trans ((hg.inside e i x hx he).trans (hz i x hx).1)

private theorem credit_at (hg : Guards A a u E m g) (hp : Partition A l)
    (hz : ∀ i, ∀ x ∈ A i, a i ≤ z x ∧ z x ≤ u i)
    (hU : minValue f ≤ U) (t : ℝ) :
    (∑ e, if m e - g < t ∧ t ≤ m e + g then f (E e) - U else 0) ≤
      2 * (f (upperSet z t) - minValue f) := by
  let S := univ.filter fun e => m e - g < t ∧ t ≤ m e + g
  rw [← sum_filter]
  calc
    _ ≤ ∑ _e ∈ S, (f (upperSet z t) - minValue f) := by
      refine sum_le_sum fun e he => ?_
      rw [hg.realized hp hz e t (mem_filter.mp he).2]
      exact sub_le_sub le_rfl hU
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hcard : (S.card : ℝ) ≤ 2 := by exact_mod_cast hg.overlap t
      exact mul_le_mul_of_nonneg_right hcard (sub_nonneg.mpr (minValue_le f _))

/-- The threshold lower bound keeps the saving for every guarded endpoint.
The incumbent only needs to dominate the true minimum. -/
theorem guard_credit (hg : Guards A a u E m g) (hp : Partition A l)
    (hz : ∀ i, ∀ x ∈ A i, a i ≤ z x ∧ z x ≤ u i)
    (h01 : ∀ x, 0 ≤ z x ∧ z x ≤ 1) (h0 : f ∅ = 0) (hU : minValue f ≤ U) :
    minValue f + g * ∑ e, (f (E e) - U) ≤ lovasz f z := by
  let T := insert 0 (insert 1 (levels z ∪
    (univ.image (fun e => m e - g) ∪ univ.image (fun e => m e + g))))
  let R := T.filter (0 < ·)
  have ht0 : 0 ∈ T := by simp [T]
  have ht1 : 1 ∈ T := by simp [T]
  have htz (x : α) : z x ∈ T := mem_insert_of_mem
    (mem_insert_of_mem (mem_union_left _ (mem_levels z x)))
  have htlo (e : κ) : m e - g ∈ T := mem_insert_of_mem (mem_insert_of_mem
    (mem_union_right _ (mem_union_left _ (mem_image_of_mem (fun j => m j - g) (mem_univ e)))))
  have hthi (e : κ) : m e + g ∈ T := mem_insert_of_mem (mem_insert_of_mem
    (mem_union_right _ (mem_union_right _ (mem_image_of_mem (fun j => m j + g) (mem_univ e)))))
  have htmax (t : ℝ) (ht : t ∈ T) : t ≤ 1 := by
    simp only [T, mem_insert, mem_union, levels, mem_image] at ht
    rcases ht with rfl | rfl | ⟨x, _, rfl⟩ | ⟨e, _, rfl⟩ | ⟨e, _, rfl⟩
    · exact zero_le_one
    · exact le_rfl
    · exact (h01 x).2
    · exact (sub_le_self _ hg.nonneg).trans ((le_add_of_nonneg_right hg.nonneg).trans (hg.stop e))
    · exact hg.stop e
  have htotal : ∑ t ∈ R, levelGap T t = 1 := by
    have hr : R = T.filter (fun t => 0 < t ∧ t ≤ 1) :=
      filter_congr fun t ht => ⟨fun h => ⟨h, htmax t ht⟩, And.left⟩
    rw [hr, sum_levelGap ht0 ht1 zero_le_one, sub_zero]
  have hwin (e : κ) :
      ∑ t ∈ R with m e - g < t ∧ t ≤ m e + g, levelGap T t = 2 * g := by
    have he : R.filter (fun t => m e - g < t ∧ t ≤ m e + g) =
        T.filter (fun t => m e - g < t ∧ t ≤ m e + g) := by
      rw [show R = T.filter (0 < ·) from rfl, filter_filter]
      exact filter_congr fun _ _ => ⟨And.right, fun h => ⟨(hg.start e).trans_lt h.1, h⟩⟩
    have hle : m e - g ≤ m e + g :=
      (sub_le_self _ hg.nonneg).trans (le_add_of_nonneg_right hg.nonneg)
    rw [he, sum_levelGap (htlo e) (hthi e) hle]
    ring
  have hleft :
      (∑ t ∈ R, levelGap T t *
        ∑ e, if m e - g < t ∧ t ≤ m e + g then f (E e) - U else 0) =
        2 * g * ∑ e, (f (E e) - U) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter, ← sum_mul, hwin]
  have hright : (∑ t ∈ R, levelGap T t * (2 * (f (upperSet z t) - minValue f))) =
      2 * (lovasz f z - minValue f) := by
    rw [common_levels h0 _ T ht0 (fun x => (h01 x).1) htz, zero_mul, zero_add]
    simp_rw [mul_left_comm (levelGap T _) (2 : ℝ), ← mul_sum, mul_sub, sum_sub_distrib,
      ← sum_mul, htotal, one_mul]
    exact mul_sub _ _ _
  have hsum := sum_le_sum (s := R) fun t _ =>
    mul_le_mul_of_nonneg_left (credit_at hg hp hz hU t) (levelGap_nonneg T t)
  rw [hleft, hright] at hsum
  linarith only [hsum]

variable [Fintype ι] [DecidableEq ι] [LinearOrder β]
  {r : α ↪ β} {b : α → ℝ} {d : ℕ} {L : ℝ}

/-- The zero-shift competitor, retaining the entire endpoint saving. -/
theorem unshifted (hp : Partition A l) (hf : IsSubmodular f) (h0 : f ∅ = 0)
    (hb : IsLift A r f b ∅ l) (hlen : l.length ≤ 2 ^ d) (c : α → ℝ)
    (hau : ∀ i, a i ≤ u i) (hspan : ∀ i, ∀ x ∈ A i, a i ≤ c x ∧ c x ≤ u i)
    (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, u i ≤ 1)
    (hbound : ∀ R, Transport.loss (table A f) (endpoint a u R) (totals A b) ≤ L)
    (hU : minValue f ≤ U) (hg : Guards A a u E m g) :
    minValue f + g * ∑ e, (f (E e) - U) ≤ (∑ x, b x * c x) + 4 * ((d : ℝ) + 1) * L := by
  obtain ⟨z, hz, hcost⟩ := bounded_candidate A r hp hf h0 hb hlen c 0 hau hspan
    (by simpa using ha) (by simpa using hbound)
  simp only [Pi.zero_apply, add_zero, mul_zero, sum_const_zero] at hz hcost
  have hz01 (x : α) : 0 ≤ z x ∧ z x ≤ 1 := by
    obtain ⟨i, _, hx⟩ := (Slab.mem_cover_iff A l x).mp (hp.full.symm ▸ mem_univ x)
    exact ⟨(ha i).trans (hz i x hx).1, (hz i x hx).2.trans (hu i)⟩
  exact (guard_credit hg hp hz hz01 h0 hU).trans hcost

/-- Each treated slab contributes two tagged endpoints, including shared ones. -/
def slabEndpoint (D : Layout α ι σ) (e : σ × Bool) : Finset α :=
  if e.2 then D.start e.1 ∪ D.region e.1 else D.start e.1

variable [Fintype σ] {D : Layout α ι σ}

omit [Fintype κ] in
/-- The retained credit is exactly the sum used in the reference-slab bound. -/
theorem visit_unshifted (V : Visit D r) (hl : l.Perm D.order)
    (hb : IsLift D.A r V.f b ∅ l) (hlen : l.length ≤ 2 ^ d) (c : α → ℝ)
    (hau : ∀ i, a i ≤ u i) (hspan : ∀ i, ∀ x ∈ D.A i, a i ≤ c x ∧ c x ≤ u i)
    (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, u i ≤ 1)
    (hbound : ∀ R, Transport.loss (table D.A V.f) (endpoint a u R) (totals D.A b) ≤ L)
    {p : σ × Bool → ℝ} (hg : Guards D.A a u (slabEndpoint D) p g) :
    V.f V.X + g * ∑ s, V.endpointCost s ≤ (∑ x, b x * c x) + 4 * ((d : ℝ) + 1) * L := by
  have hU : minValue V.f ≤ V.U := (minValue_eq V.minimizer).le.trans V.feasible
  have hsum : (∑ e, (V.f (slabEndpoint D e) - V.U)) = ∑ s, V.endpointCost s := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_bool]
    simp only [slabEndpoint, ↓reduceIte, Bool.false_eq_true, Visit.endpointCost]
    ring
  have h := unshifted (partition_of_perm D hl) V.submodular V.normalized hb hlen c hau hspan
    ha hu hbound hU hg
  rwa [hsum, minValue_eq V.minimizer] at h

end
end SFM.Competitor
