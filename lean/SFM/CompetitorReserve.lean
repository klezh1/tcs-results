module

public import SFM.CompetitorTransport
public import SFM.CompetitorGuard

/-!
# The endpoint and transport reserve

An optimal dual potential for the balanced prices is normalized at the
dummy label. Subtracting a small multiple of this potential from twice the
representative shift produces the second competitor. The proof averages
it with the guarded zero-shift competitor, preserving half of each credit.
-/

@[expose] public section

namespace SFM.Competitor

open Finset Slab Widths SignBase Transport

noncomputable section

variable {ι α β σ : Type*} {M : ι → ι → ℝ} {cost : Option ι → Option ι → ℝ}
  {q a u e z v : ι → ℝ} {η ε τ w g κ : ℝ} {treated : ι → Prop}

/-- The representative shifts and dummy caps are measured before choosing
the extremal potential. Only the displayed pair inequalities are needed. -/
structure ReserveGeometry (M : ι → ι → ℝ) (cost : Option ι → Option ι → ℝ)
    (q a u e : ι → ℝ) (treated : ι → Prop) (η ε τ w g κ : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ cost i j
  dominated : ∀ i j, cost (some i) (some j) ≤ M i j
  small : ε ≤ η / 2
  clearance : 0 < g
  scale : 0 ≤ κ
  cap : κ * τ ≤ g / 2
  cube : ∀ i, κ * cost (some i) none ≤ a i + 2 * e i ∧
    u i + 2 * e i + κ * cost (some i) none ≤ 1
  move : ∀ i j, |2 * (e i - e j)| ≤ (ε - κ) * M i j
  seam : ∀ i j, treated i ∨ treated j → M i j ≤ τ → |2 * (e i - e j)| ≤ g / 2
  single : ∀ i j, ¬treated i → ¬treated j → q i - q j ≤ a i - u j + η / 2 * M i j
  near : ∀ i j, treated i ∨ treated j → M i j ≤ τ → q j < q i → 4 * g ≤ a i - u j
  far : ∀ i j, treated i ∨ treated j → τ < M i j → q i - q j ≤ a i - u j + 3 * w
  large : ∀ i j, τ < M i j → 3 * w ≤ η / 2 * M i j

/-- The second competitor field from the representative change and dual prices. -/
def displacement (e z : ι → ℝ) (κ : ℝ) (i : ι) := 2 * e i - κ * z i

theorem ReserveGeometry.valid (hg : ReserveGeometry M cost q a u e treated η ε τ w g κ)
    (hη : 0 ≤ η) (hn : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, |z i| ≤ cost (some i) none)
    (hz : ∀ i j, |z i - z j| ≤ cost (some i) (some j)) :
    let v := displacement e z κ
    (∀ i, 0 ≤ a i + v i) ∧ (∀ i, u i + v i ≤ 1) ∧
      (∀ i j, |v i - v j| ≤ η * M i j) ∧ SafeShift M η q a u v := by
  let v := displacement e z κ
  have hcap (i : ι) : |κ * z i| ≤ κ * cost (some i) none := by
    rw [abs_mul, abs_of_nonneg hg.scale]
    exact mul_le_mul_of_nonneg_left (hd i) hg.scale
  have hstep (i j : ι) : |v i - v j| ≤ |2 * (e i - e j)| + κ * M i j := by
    have he : v i - v j = 2 * (e i - e j) - κ * (z i - z j) := by
      simp only [v, displacement]
      ring
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul κ, abs_of_nonneg hg.scale]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((hz i j).trans (hg.dominated i j)) hg.scale)
  have hmove (i j : ι) : |v i - v j| ≤ ε * M i j := by
    linarith only [hstep i j, hg.move i j]
  have hshort (i j : ι) (ht : treated i ∨ treated j) (hij : M i j ≤ τ) :
      |v i - v j| ≤ g := by
    linarith only [hstep i j, hg.seam i j ht hij, mul_le_mul_of_nonneg_left hij hg.scale, hg.cap]
  refine ⟨?_, ?_, ?_, safe_of_geometry treated hn hη hg.small hg.clearance hmove hshort
    hg.single hg.near hg.far hg.large⟩
  · intro i
    unfold displacement
    linarith only [(hg.cube i).1, (abs_le.mp (hcap i)).2]
  · intro i
    unfold displacement
    linarith only [(hg.cube i).2, (abs_le.mp (hcap i)).1]
  · intro i j
    exact (hmove i j).trans (mul_le_mul_of_nonneg_right (by linarith only [hg.small, hη]) (hn i j))

variable [Fintype ι]

/-- Translate an attained potential so that the dummy coordinate is zero. -/
theorem balanced_potential (hc : ∀ i j, 0 ≤ cost i j) (y : ι → ℝ) :
    ∃ z : ι → ℝ, (∀ i, |z i| ≤ cost (some i) none) ∧
      (∀ i j, |z i - z j| ≤ cost (some i) (some j)) ∧
      ∑ i, y i * z i = W cost (balanced y) := by
  obtain ⟨p, hp, he⟩ := (W_isGreatest hc (balanced_total y)).1
  refine ⟨fun i => p (some i) - p none, fun i => hp _ _, ?_, ?_⟩
  · intro i j
    rw [sub_sub_sub_cancel_right]
    exact hp _ _
  · rw [he, Fintype.sum_option]
    simp only [balanced, mul_sub, sum_sub_distrib, ← sum_mul, mul_neg]
    rw [neg_add_eq_sub, mul_comm (p none)]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype α] [DecidableEq α] [DecidableEq ι] [LinearOrder β]
  {r : α ↪ β} {D : Layout α ι σ} {l : List ι} {b : α → ℝ}

/-- The lift of the representative change is constant on each atom. -/
def shiftedPair (A : ι → Finset α) (b c : α → ℝ) (e : ι → ℝ) (X : Finset α) : ℝ :=
  ∑ i, ∑ x ∈ A i, b x * (c x + e i - Posterior.bit X x)

/-- Difference of the rounded center from the representative-adjusted scores. -/
def remainder (A : ι → Finset α) (b c : α → ℝ) (e q : ι → ℝ) : ℝ :=
  ∑ i, ∑ x ∈ A i, b x * (q i - c x - e i)

theorem shiftedPair_eq (A : ι → Finset α) (hp : Partition A l)
    (b c : α → ℝ) (e : ι → ℝ) (X : Finset α) :
    shiftedPair A b c e X =
      (∑ x, b x * c x) + (∑ i, totals A b i * e i) - ∑ x ∈ X, b x := by
  have hb : (∑ x, b x * Posterior.bit X x) = ∑ x ∈ X, b x := by
    simp only [Posterior.bit, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
  rw [← hb, hp.sum_atoms A, hp.sum_atoms A (fun x => b x * Posterior.bit X x)]
  simp only [shiftedPair, totals, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, sum_mul]

theorem remainder_eq (A : ι → Finset α) (hp : Partition A l)
    (b c : α → ℝ) (e q : ι → ℝ) :
    remainder A b c e q =
      (∑ i, q i * totals A b i) - (∑ x, b x * c x) - ∑ i, totals A b i * e i := by
  rw [hp.sum_atoms A (fun x => b x * c x)]
  simp only [remainder, totals, mul_sub, sum_sub_distrib, sum_mul, mul_comm (q _)]

/-- The gap identity holds without ordering or geometry assumptions and
allows arbitrary prices on the individual labels. -/
theorem visit_identity (V : Visit D r) (b c : α → ℝ) (e : ι → ℝ) :
    V.gap + (V.f V.X - ∑ x ∈ V.X, b x) =
      loss (table D.A V.f) D.q (totals D.A b) + shiftedPair D.A b c e V.X +
        remainder D.A b c e D.q := by
  have hp := partition_of_perm D (.refl _)
  rw [Visit.gap, loss, reference_score, shiftedPair_eq D.A hp, remainder_eq D.A hp]
  ring

variable [Fintype σ] {J K C : ℝ} {q' : ι → ℝ} {mid lo hi : σ → ℝ}
  {p : σ × Bool → ℝ} {d : ℕ}

/-- Both competitor estimates with the explicit cost of the support tests
and the measured contribution of the slab spans. -/
theorem visit_competitor (V : Visit D r) (hl : l.Perm D.order)
    (hb : IsLift D.A r V.f b ∅ l) (hlen : l.length ≤ 2 ^ d) (c : α → ℝ)
    (hs : Support (table D.A V.f) M D.q V.g η J K)
    (ho : RangeOrder (preceding D) (including D) a u q' C mid lo hi)
    (hau : ∀ i, a i ≤ u i) (hspan : ∀ i, ∀ x ∈ D.A i, a i ≤ c x ∧ c x ≤ u i)
    (hC : 0 ≤ C) (hq : ∀ i j, |(q' - D.q) i - (q' - D.q) j| ≤ η * M i j)
    (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, u i ≤ 1)
    (hg : Guards D.A a u (slabEndpoint D) p g)
    (ha' : ∀ i, 0 ≤ a i + v i) (hu' : ∀ i, u i + v i ≤ 1)
    (hv : ∀ i j, |v i - v j| ≤ η * M i j) (hsafe : SafeShift M η D.q a u v) :
    let y := totals D.A b
    let t := loss (table D.A V.f) D.q y
    let B := baseBudget C J K t (∑ s, (hi s - lo s) * V.L s)
    (V.f V.X + g * ∑ s, V.endpointCost s ≤ (∑ x, b x * c x) + 4 * ((d : ℝ) + 1) * B) ∧
    V.f V.X ≤ (∑ x, b x * c x) + (∑ i, y i * v i) +
      4 * ((d : ℝ) + 1) * (B + shiftCharge J K t) := by
  have h := visit_losses V hl hb hs ho hau hC hq hv hsafe
  refine ⟨visit_unshifted V hl hb hlen c hau hspan ha hu (fun R => (h R).1) hg, ?_⟩
  rw [← minValue_eq V.minimizer]
  exact shifted D.A r (partition_of_perm D hl) V.submodular V.normalized hb hlen c v hau hspan
    ha' hu' (fun R => (h R).2)

/-- The endpoint and transport reserve for arbitrary atom orders at a visit.
The order estimate enters through the explicit support interface. -/
theorem visit_reserve (V : Visit D r) (hl : l.Perm D.order)
    (hb : IsLift D.A r V.f b ∅ l) (hlen : l.length ≤ 2 ^ d) (c : α → ℝ)
    (hs : Support (table D.A V.f) M D.q V.g η J K)
    (ho : RangeOrder (preceding D) (including D) a u q' C mid lo hi)
    (hau : ∀ i, a i ≤ u i) (hspan : ∀ i, ∀ x ∈ D.A i, a i ≤ c x ∧ c x ≤ u i)
    (hC : 0 ≤ C) (hq : ∀ i j, |(q' - D.q) i - (q' - D.q) j| ≤ η * M i j)
    (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, u i ≤ 1)
    (hg : Guards D.A a u (slabEndpoint D) p g)
    (hgeo : ReserveGeometry M cost D.q a u e treated η ε τ w g κ) :
    let y := totals D.A b
    let t := loss (table D.A V.f) D.q y
    let B := baseBudget C J K t (∑ s, (hi s - lo s) * V.L s)
    (V.f V.X - ∑ x ∈ V.X, b x) + g / 2 * (∑ s, V.endpointCost s) +
      κ / 2 * W cost (balanced y) ≤
      shiftedPair D.A b c e V.X + 4 * ((d : ℝ) + 1) * (B + shiftCharge J K t / 2) := by
  obtain ⟨z, hd, hz, hmax⟩ := balanced_potential hgeo.nonneg (totals D.A b)
  obtain ⟨ha', hu', hv, hsafe⟩ := hgeo.valid hs.slope hs.nonneg hd hz
  obtain ⟨hzero, hmove⟩ := visit_competitor V hl hb hlen c hs ho hau hspan hC hq
    ha hu hg ha' hu' hv hsafe
  have hdot : (∑ i, totals D.A b i * displacement e z κ i) =
      2 * (∑ i, totals D.A b i * e i) - κ * W cost (balanced (totals D.A b)) := by
    rw [← hmax, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold displacement; ring
  rw [hdot] at hmove
  dsimp only
  rw [shiftedPair_eq D.A (partition_of_perm D hl)]
  linarith only [hzero, hmove]

end
end SFM.Competitor
