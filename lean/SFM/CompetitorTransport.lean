module

public import SFM.CompetitorBlocks

/-!
# Transport and ordering hypotheses for the shifted endpoints

The support interface separates the dual test from the estimate on orders
having only small inversions. The test follows from a finite separating
family. The estimate on complete orders remains an explicit hypothesis.
-/

@[expose] public section

namespace SFM.Competitor

open Finset Slab Widths SignBase Greedy Transport

noncomputable section

variable {ι : Type*} {M : ι → ι → ℝ} {q a u v : ι → ℝ} {η : ℝ}

/-- Every allowed endpoint choice respects the required strict comparisons. -/
def SafeShift (M : ι → ι → ℝ) (η : ℝ) (q a u v : ι → ℝ) : Prop :=
  ∀ i j, η * M i j < q i - q j → u j + v j < a i + v i

/-- Short pairs involving a treated atom use the true clearance. Distant
pairs can instead absorb both endpoint errors in the payment distance. -/
theorem safe_of_geometry (treated : ι → Prop) {ε g τ w : ℝ}
    (hn : ∀ i j, 0 ≤ M i j) (hη : 0 ≤ η) (he : ε ≤ η / 2) (hg : 0 < g)
    (hv : ∀ i j, |v i - v j| ≤ ε * M i j)
    (hshort : ∀ i j, treated i ∨ treated j → M i j ≤ τ → |v i - v j| ≤ g)
    (hsingle : ∀ i j, ¬treated i → ¬treated j → q i - q j ≤ a i - u j + η / 2 * M i j)
    (hnear : ∀ i j, treated i ∨ treated j → M i j ≤ τ → q j < q i → 4 * g ≤ a i - u j)
    (hfar : ∀ i j, treated i ∨ treated j → τ < M i j → q i - q j ≤ a i - u j + 3 * w)
    (hlarge : ∀ i j, τ < M i j → 3 * w ≤ η / 2 * M i j) :
    SafeShift M η q a u v := by
  intro i j hij
  have hmove := (abs_sub_le_iff.mp (hv i j)).2.trans (mul_le_mul_of_nonneg_right he (hn i j))
  by_cases ht : treated i ∨ treated j
  · rcases le_or_gt (M i j) τ with hs | hs
    · have hq := sub_pos.mp ((mul_nonneg hη (hn i j)).trans_lt hij)
      linarith only [hg, hnear i j ht hs hq, (abs_sub_le_iff.mp (hshort i j ht hs)).2]
    · linarith only [hij, hmove, hfar i j ht hs, hlarge i j hs]
  · obtain ⟨hi, hj⟩ := not_or.mp ht
    linarith only [hij, hmove, hsingle i j hi hj]

variable [Fintype ι] [DecidableEq ι]
  {f : Finset ι → ℝ} {g y : ι → ℝ} {J K : ℝ}

/-- The estimate for full orders with only the permitted inversions. -/
def OrderedLoss (f : Finset ι → ℝ) (M : ι → ι → ℝ) (q : ι → ℝ) (η K : ℝ) : Prop :=
  ∀ p : ι ≃ Fin (Fintype.card ι), (∀ i j, η * M i j < q i - q j → p i < p j) →
    loss f q (greedyOn p.toEmbedding f univ) ≤ K

/-- Input from the support comparison. The radius used by the transport
test may be decreased to the radius valid for the ordered-loss estimate. -/
structure Support (f : Finset ι → ℝ) (M : ι → ι → ℝ) (q g : ι → ℝ) (η J K : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ M i j
  slope : 0 ≤ η
  base : IsBase f g
  test : ∀ y, IsBase f y → η * W M (y - g) ≤ J + loss f q y
  ordered : OrderedLoss f M q η K

/-- The additive charge for one displacement of an endpoint score. -/
def shiftCharge (J K t : ℝ) := 2 * J + K + t

private theorem Support.pair (hs : Support f M q g η J K)
    (hy : IsBase f y) (hv : ∀ i j, |v i - v j| ≤ η * M i j) :
    ∑ i, v i * (y - g) i ≤ J + loss f q y := by
  have hz : ∑ i, (y - g) i = 0 := by
    simp only [Pi.sub_apply, sum_sub_distrib, hy.2, hs.base.2, sub_self]
  exact (dot_le_mul_W hs.nonneg hz hs.slope hv).trans (hs.test y hy)

/-- A support maximizer for the new score need only be ordered with respect
to the original center. The old score itself can be arbitrary. -/
theorem Support.move (hs : Support f M q g η J K)
    (hf : IsSubmodular f) (he : f ∅ = 0) (hy : IsBase f y) (z : ι → ℝ)
    (hv : ∀ i j, |v i - v j| ≤ η * M i j)
    (ho : ∀ i j, η * M i j < q i - q j → (z + v) j < (z + v) i) :
    loss f (z + v) y ≤ loss f z y + shiftCharge J K (loss f q y) := by
  obtain ⟨p, hp⟩ := exists_sorted (z + v)
  let x := greedyOn p.toEmbedding f univ
  have hx : IsBase f x := isBase_greedyOn p.toEmbedding hf he
  have hsorted : ∀ i j, η * M i j < q i - q j → p i < p j := by
    intro i j hij
    have hlt := ho i j hij
    rcases lt_trichotomy (p i) (p j) with h | h | h
    · exact h
    · exact False.elim (hlt.ne (congrArg (z + v) (p.injective h.symm)))
    · exact False.elim (hlt.not_ge (hp j i h))
  have horder : loss f q x ≤ K := hs.ordered p hsorted
  have hpos := (hs.pair hx hv).trans (add_le_add le_rfl horder)
  have hneg := hs.pair (v := -v) hy (fun i j => by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hv i j)
  have hmax : lovasz f (z + v) = ∑ i, (z + v) i * x i :=
    greedyOn_attains p.toEmbedding he _ hp
  rw [loss, hmax, loss, shiftCharge]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, neg_mul, add_mul, mul_sub,
    sum_add_distrib, sum_sub_distrib, sum_neg_distrib] at hpos hneg ⊢
  linarith only [hpos, hneg, dot_le_lovasz hx z]

/-- Replacing the rounded singleton scores by the original scores uses
one displacement at the center. -/
theorem Support.center (hs : Support f M q g η J K) (hf : IsSubmodular f)
    (he : f ∅ = 0) (hy : IsBase f y) (q' : ι → ℝ)
    (hq : ∀ i j, |(q' - q) i - (q' - q) j| ≤ η * M i j) :
    loss f q' y ≤ loss f q y + shiftCharge J K (loss f q y) := by
  have ho (i j : ι) (hij : η * M i j < q i - q j) :
      (q + (q' - q)) j < (q + (q' - q)) i := by
    rw [Pi.add_apply, Pi.add_apply]
    linarith only [hij, (abs_sub_le_iff.mp (hq i j)).2]
  simpa only [add_sub_cancel] using hs.move hf he hy q hq ho

/-- Reversal tests on the extreme pair of endpoints imply the result
simultaneously for all masks. -/
theorem Support.mask (hs : Support f M q g η J K)
    (hf : IsSubmodular f) (he : f ∅ = 0) (hy : IsBase f y)
    (hau : ∀ i, a i ≤ u i) (hv : ∀ i j, |v i - v j| ≤ η * M i j)
    (ho : SafeShift M η q a u v) (R : Finset ι) :
    loss f (endpoint a u R + v) y ≤ loss f (endpoint a u R) y + shiftCharge J K (loss f q y) := by
  refine hs.move hf he hy _ hv ?_
  intro i j hij
  have hleft : endpoint a u R j ≤ u j := by unfold endpoint; split <;> first | rfl | exact hau j
  have hright : a i ≤ endpoint a u R i := by unfold endpoint; split <;> first | rfl | exact hau i
  exact (add_le_add hleft le_rfl).trans_lt ((ho i j hij).trans_le (add_le_add hright le_rfl))

variable {α β σ : Type*} [Fintype α] [DecidableEq α] [LinearOrder β]
  {r : α ↪ β} {D : Layout α ι σ}

/-- The reference score really is the quotient extension at the center. -/
theorem reference_score (V : Visit D r) : lovasz (table D.A V.f) D.q = V.score := by
  have he : table D.A V.f ∅ = 0 := by simp [table, V.normalized]
  rw [Posterior.lovasz_eq_layers he D.lo, Visit.score, ← weighted_threshold D.q V.g D.lo]
  refine sum_congr rfl fun t _ => ?_
  have hcut : (upperSet D.q t).biUnion D.A = D.cut t := by
    ext x
    simp only [Layout.cut, Slab.mem_cover_iff, List.mem_filter, decide_eq_true_eq,
      mem_biUnion, mem_upperSet]
    have hall (i : ι) : i ∈ D.order := List.mem_toFinset.mp (D.all.symm ▸ mem_univ i)
    simp only [hall, true_and]
  rw [table, hcut, D.threshold_total V.submodular V.normalized V.lift]
  rfl

/-- The support interface follows from the unconditional discrete transport
test and a separate estimate on complete ordered permutations. -/
theorem support_of_fields (V : Visit D r) {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    (w : τ → ι → ℝ) {C : ℝ} (hn : ∀ i j, 0 ≤ M i j) (hc : 1 ≤ C)
    (hdom : ∀ i j, M i j ≤ C * univ.sup' univ_nonempty (fun k => |w k i - w k j|))
    (hη : 0 ≤ η) (hrad : η ≤ (128 * C * (Fintype.card τ : ℝ) ^ 3)⁻¹)
    (hord : OrderedLoss (table D.A V.f) M D.q η K) :
    Support (table D.A V.f) M D.q V.g η
      (∑ k, centeredWidth (table D.A V.f) D.q (w k)) K := by
  have hp := partition_of_perm D (.refl _)
  have hg : IsBase (table D.A V.f) V.g := table_isBase D.A hp V.base
  refine ⟨hn, hη, hg, ?_, hord⟩
  intro y hy
  exact Transport.test (table_submodular D.A V.submodular hp.separate)
    (by simp [table, V.normalized]) hg (reference_score V) hy w hn hc hdom hη hrad

variable [Fintype σ] {l : List ι} {b : α → ℝ} {C : ℝ} {q' : ι → ℝ} {mid lo hi : σ → ℝ}

/-- The full loss bound before the final displacement, with each width
charged only for the true span of its own slab. -/
def baseBudget (C J K t spans : ℝ) : ℝ := C * (t + shiftCharge J K t) + spans

theorem visit_losses (V : Visit D r) (hl : l.Perm D.order)
    (hb : IsLift D.A r V.f b ∅ l) (hs : Support (table D.A V.f) M D.q V.g η J K)
    (ho : RangeOrder (preceding D) (including D) a u q' C mid lo hi)
    (hau : ∀ i, a i ≤ u i) (hC : 0 ≤ C)
    (hq : ∀ i j, |(q' - D.q) i - (q' - D.q) j| ≤ η * M i j)
    (hv : ∀ i j, |v i - v j| ≤ η * M i j) (hsafe : SafeShift M η D.q a u v)
    (R : Finset ι) :
    let y := totals D.A b
    let t := loss (table D.A V.f) D.q y
    let B := baseBudget C J K t (∑ s, (hi s - lo s) * V.L s)
    loss (table D.A V.f) (endpoint a u R) y ≤ B ∧
      loss (table D.A V.f) (endpoint a u R + v) y ≤ B + shiftCharge J K t := by
  have hp := partition_of_perm D hl
  have hf := table_submodular D.A V.submodular hp.separate
  have he : table D.A V.f ∅ = 0 := by simp [table, V.normalized]
  have hy := table_isBase D.A hp
    (lift_isBase D.A r V.submodular V.normalized (hp.pairwise D.A) hp.full hb)
  have hcenter := hs.center hf he hy q' hq
  have hbase := (visit_endpoint_loss V hl hb ho hau hC R).trans
    (add_le_add (mul_le_mul_of_nonneg_left hcenter hC) le_rfl)
  exact ⟨hbase, (hs.mask hf he hy hau hv hsafe R).trans (add_le_add hbase le_rfl)⟩

end
end SFM.Competitor
