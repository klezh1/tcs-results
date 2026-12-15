module

public import SFM.InternalPriceDraw
public import SFM.PriceTransportPosterior

/-!
# Information cost of an internal signal

The ordinary experiment and the experiment conditioned on the hidden
event use the same observable partition. A relative change estimate
for the two bits of any treated representative pair then suffices for
all coordinates of the internal price reading at once.
-/

@[expose] public section
namespace SFM.InternalPrice

open Finset Slab SlabSlack PriceTransport Movement Real
open scoped Classical
noncomputable section

variable {α ι σ β Ω J U T L K : Type*} {Z : L → Type*}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {s : Scale ι}

omit [Fintype α] in
private theorem discrepancy_le_split {x y : α} {A : Finset α} (hx : x ∈ A) (X : Finset α) :
    Pressure.disagreement X x y ≤ Pressure.splitMark X A y := by
  unfold Pressure.splitMark
  by_cases he : X ∩ A = if y ∈ X then A else ∅
  · rw [ite_eq_left he]
    by_cases hy : y ∈ X
    · rw [ite_eq_left hy] at he
      have h := (mem_inter.mp (he.symm ▸ hx : x ∈ X ∩ A)).1
      simp [Pressure.disagreement, Posterior.bit, h, hy]
    · rw [ite_eq_right hy] at he
      have h : x ∉ X := fun hX =>
        notMem_empty x (he ▸ (mem_inter.mpr ⟨hX, hx⟩ : x ∈ X ∩ A))
      simp [Pressure.disagreement, Posterior.bit, h, hy]
  rw [ite_eq_right he]
  exact Pressure.disagreement_le_one _ _ _

variable (H : Family D r s Ω J)

/-- We need the mean of the absolute bit contrast, even if its signed
mean happens to vanish. The edge bound applies to the retained law. -/
theorem rep_disagreement {k τ : ℝ} (hk : 0 ≤ k) (hτ : 0 ≤ τ)
    (he : H.EdgeControl k τ) (x : α) :
    H.ν.mean (fun o => Pressure.disagreement (H.V o).X x (D.rep x)) ≤ 2 * k * τ := by
  by_cases hx : x ∈ D.treated
  · obtain ⟨i, _, hi⟩ := (mem_cover_iff D.A D.order x).mp (D.full.symm ▸ mem_univ x)
    obtain ⟨E, hE⟩ := he
    obtain ⟨hs, hsize, hb⟩ := hE i ⟨x, hi, hx⟩
    rw [D.same i x hi]
    calc
      _ ≤ ∑ o ∈ H.ν.support, H.ν.prob o * ∑ e ∈ E i,
          Pressure.disagreement (H.V o).X e.1 e.2 := by
        refine sum_le_sum fun o ho => mul_le_mul_of_nonneg_left ?_ (H.ν.nonneg o ho)
        exact (discrepancy_le_split hi _).trans (Pressure.splitMark_le_edges hs (D.inside i) _)
      _ ≤ ∑ _e ∈ E i, 2 * τ := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_le_sum hb
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_right hsize hτ]
  · simp only [D.outside_rep hx, Pressure.disagreement, sub_self, abs_zero,
      SlabSlack.Law.mean, mul_zero, sum_const_zero]
    exact mul_nonneg (mul_nonneg two_pos.le hk) hτ

variable {H} {P : Signal H.ν α} [Fintype U] {μ : Resample.Law U} {t : U → T} {G : U → Prop}

/-- Equality of the retained bits on the support of the coupling. -/
def SameBits (C : Coupling P μ t G) (X : α → U → Bool) : Prop :=
  ∀ i a, 0 < P.joint.p a →
    Posterior.bit (H.V a.1).X i = flag (fun u => X i u = true) (C.map a)

theorem coupled_gap {C : Coupling P μ t G} {X : α → U → Bool}
    (h : SameBits (H := H) C X) (i j : α) :
    gap G (X i) (X j) μ.p / prob μ.p G =
      H.ν.mean (fun o => Pressure.disagreement (H.V o).X i j) := by
  have he := C.mean_bit (fun u => decide (X i u ≠ X j u))
    (fun o => Pressure.disagreement (H.V o).X i j) (by
      intro a ha
      rw [Pressure.disagreement, h i a ha, h j a ha]
      cases hi : X i (C.map a) <;> cases hj : X j (C.map a) <;> simp [flag, hi, hj])
  rw [he, gap_eq, center, ones]
  simp only [decide_eq_true_eq]

theorem coupled_contrast {C : Coupling P μ t G} {X : α → U → Bool}
    (h : SameBits (H := H) C X) (i : α) {a : P.State} (ha : 0 < P.joint.p a) :
    |P.post H.insideW a i| =
      |contrast G (X i) (X (D.rep i)) (Resample.kernel μ t (C.map a)) /
          prob (Resample.kernel μ t (C.map a)) G -
        contrast G (X i) (X (D.rep i)) μ.p / prob μ.p G| := by
  have hm (j : α) : H.p j = center G (X j) μ.p :=
    C.mean_bit (X j) (fun o => Posterior.bit (H.V o).X j) (h j)
  have hp (j : α) := C.post_bit (X j) (fun o => Posterior.bit (H.V o).X j) (h j) ha
  rw [H.post_internal P a ha i, Layout.contrast, Family.movement, Family.movement,
    hm, hm, hp, hp, contrast_eq, contrast_eq, abs_sub_comm]
  simp only [center, sub_div]
  congr 1
  ring

variable [Fintype L] [∀ l, Fintype (Z l)]

/-- This number uses only an upper bound on the ordinary expected
information drop, with no lower bound on the actual reading scale. -/
def displacement (k τ κ ε gain : ℝ) :=
  2 * k * τ * (4 * √(κ * gain) + 4 * (κ * gain) + 10 * ε)

theorem internal_motion {C : Coupling P μ t G} {X : α → U → Bool}
    (h : SameBits (H := H) C X) {k τ κ ε gain : ℝ}
    (hk : 0 ≤ k) (hτ : 0 ≤ τ) (he : H.EdgeControl k τ) (hκ : 0 ≤ κ)
    (hz : 1 / 2 ≤ prob μ.p G) (hε : 1 - prob μ.p G ≤ ε)
    (R : Records U L Z) (hcov : ∀ i, Covered μ R G (X i) (X (D.rep i)) κ)
    (hg : avg μ (spent μ t R) ≤ gain) :
    ∃ move : P.State → ℝ, (∀ a, 0 ≤ move a) ∧
      (∀ a, 0 < P.joint.p a → ∀ i, |P.post H.insideW a i| ≤ move a) ∧
      avg P.joint move ≤ displacement k τ κ ε gain := by
  let I := fun u => κ * spent μ t R u
  let W := fun u => omega μ t G (I u) u
  have hi : ∀ u, 0 ≤ I u := fun u => mul_nonneg hκ (spent_nonneg μ t R u)
  have hω : ∀ u, 0 ≤ W u := fun u => omega_nonneg μ t G (hi u) u
  have hkτ := mul_nonneg (mul_nonneg two_pos.le hk) hτ
  refine ⟨fun a => 2 * k * τ * W (C.map a), fun _ => mul_nonneg hkτ (hω _), ?_, ?_⟩
  · intro a ha i
    have hrel := conditional_motion μ t R G (X i) (X (D.rep i)) (le_refl _)
      (hcov i) C.retained_positive (C.posterior_pos ha)
    change _ ≤ 2 * k * τ * W (C.map a)
    rw [coupled_contrast h i ha, mul_comm (2 * k * τ) (W (C.map a))]
    refine (le_add_of_nonneg_left (abs_nonneg _)).trans (hrel.trans ?_)
    exact mul_le_mul_of_nonneg_left
      ((coupled_gap h i (D.rep i)).le.trans (rep_disagreement H hk hτ he i)) (hω (C.map a))
  · rw [avg_scale, C.law W, displacement]
    apply mul_le_mul_of_nonneg_left _ hkτ
    have hc := conditional_all μ t G I hi
      (fun _ _ h => congrArg (κ * ·) (spent_fiber μ t R h)) hz hε
    have hi' : avg μ I ≤ κ * gain := by
      rw [show avg μ I = κ * avg μ (spent μ t R) from avg_scale μ κ _]
      exact mul_le_mul_of_nonneg_left hg hκ
    exact hc.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hi') (by norm_num)) (mul_le_mul_of_nonneg_left hi'
        (by norm_num))) le_rfl)

variable [Fintype K]

/-- The two internal experiments can be analyzed by this same lemma.
Their allowance, transcript, price and movement law can all differ. -/
theorem certified_draw (d : Draw H.ν α K) (record : Ω → K → ℕ)
    {target : Ω → α → ℝ} {cap k τ κ ε gain budget : ℝ} (g : Draw.Grid cap)
    (hd : d.Spec H.θ target cap) (hr : d.Resolves H.θ g record) (hc : 0 ≤ cap)
    (C : Coupling (d.signal H.θ record) μ t G) (X : α → U → Bool)
    (h : SameBits (H := H) C X) (hk : 0 ≤ k) (hτ : 0 ≤ τ)
    (he : H.EdgeControl k τ) (hκ : 0 ≤ κ) (hz : 1 / 2 ≤ prob μ.p G)
    (hε : 1 - prob μ.p G ≤ ε) (R : Records U L Z)
    (hcov : ∀ i, Covered μ R G (X i) (X (D.rep i)) κ)
    (hg : avg μ (spent μ t R) ≤ gain)
    (hsmall : 2 * (Fintype.card α * g.δ) + cap * displacement k τ κ ε gain ≤ budget) :
    Nonempty ((d.signal H.θ record).Internal (H.normalized target) H.insideW budget) := by
  obtain ⟨move, hp, hm, ha⟩ := internal_motion h hk hτ he hκ hz hε R hcov hg
  refine ⟨⟨_, _, _, move, hc, ?_, Draw.Spec.signal_precision d _ hd H.θ_pos hr,
    Draw.Spec.signal_cap d _ hd H.θ_pos record, fun a _ => hp a, hm, ha, hsmall⟩⟩
  intro o ho
  funext i
  rw [d.signal_mean, hd.exactMean o ho]
  rfl

end
end SFM.InternalPrice
