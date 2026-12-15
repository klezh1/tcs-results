module
public import SFM.SparseAssembly
public import SFM.BaseFieldSignature
public import SFM.LiveProgressBoost
public import SFM.RepairScale

/-!
# Diameter of sparse tiles from actual signed slots

Only equality on the current enlargement is relevant, so slot ranges
may be local. The fresh shift and the stored common shift need not
agree. At periods above the inverse cube root we use the plain slot
and the coefficient bound instead of common masks.
-/

@[expose] public section
namespace SFM.Sparse
open Finset BaseField CenterUpdate EpochCounts Budget LiveProgress
noncomputable section

variable {ι Z : Type} {i j : ι} {u : ℝ} {q : ι → ℝ} {z : Z → ι → ℝ}

/-- The entire grid is on a subset, usually one enlargement. A common
translation of each field may encode an independent phase for its batch. -/
def Match (u : ℝ) (q : ι → ℝ) (z : Z → ι → ℝ) (i j : ι) : Prop :=
  ∃ (A : Finset ι) (hi : i ∈ A) (hj : j ∈ A) (N : ℕ) (a b : ℝ),
    ∃ v : Z → A → ℝ, (∀ k x y, v k x - v k y = z k x.val - z k y.val) ∧
      Slots.Tracks N a b u (q ∘ Subtype.val : A → ℝ) v ∧
      Slots.signature N b u (q ∘ Subtype.val : A → ℝ) v ⟨i,hi⟩ =
      Slots.signature N b u (q ∘ Subtype.val : A → ℝ) v ⟨j,hj⟩

theorem Match.diff (e : Match u q z i j) (k : Z) : |z k i-z k j| ≤ u := by
  obtain ⟨A,hi,hj,N,a,b,w,hw,h,hh⟩ := e
  obtain ⟨v,hv⟩ := h.signed_field ⟨i,hi⟩ ⟨j,hj⟩ k
  rw [hh,sub_self,abs_zero,zero_add,mul_one,hw] at hv
  exact hv

theorem Match.plain (e : Match u q z i j) (k : Z) (hk : z k = 0) : |q i-q j| ≤ u := by
  obtain ⟨A,hi,hj,N,a,b,w,hw,h,hh⟩ := e
  have hv := h.coordinate ⟨i,hi⟩ ⟨j,hj⟩ (k,true)
  rw [hh,sub_self,abs_zero,zero_add,mul_one] at hv
  have he := hw k ⟨i,hi⟩ ⟨j,hj⟩
  rw [hk,Pi.zero_apply,Pi.zero_apply,sub_self] at he
  simp only [Slots.score, ite_true, Pi.add_apply, Function.comp_apply,
    sub_eq_zero.mp he,add_sub_add_right_eq_sub] at hv
  exact hv

variable {χ J : Type} {lift : ι ↪ χ} {s : Scale} {w : ι → ℝ}
  {raw : ι → ι → ℝ} {l : χ → χ → ℝ} {r γ : ℝ}
  {G : Geometry χ J} {p : χ → ℝ} {key : J}

theorem boost_cap (h : Reset s G p lift w) (hγ : γ ≤ s.p (-14911999)) (i j : ι) :
    basal s w (p ∘ lift) (pull G lift) i j ≤ Boost.plus G key p γ (lift i) (lift j) ∧
    Boost.plus G key p γ (lift i) (lift j) ≤
      max (basal s w (p ∘ lift) (pull G lift) i j) (s.p (-14911999)) := by
  rw [Boost.plus,h.base]
  refine ⟨le_max_left _ _,max_le_max le_rfl ?_⟩
  exact (mul_le_mul_of_nonneg_right hγ ((Boost.M_pseudo G key).nonneg _ _)).trans
    (mul_le_of_le_one_right (s.nn _) ((contract_le (G.available key) _ _ _).trans
      (h.raw_le i j)))

theorem Live.coarse (live : Live s lift q w raw l r)
    (hw : ∀ i, w i ≤ s.p (-15872000)) (i j : ι) :
    basal s w q raw i j ≤ s.p (-14911999) + |q i - q j|/16 := by
  have hd : discount s (raw i j) ≤ s.p (-16000256) := by
    refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    exact mul_le_of_le_one_right (s.nn _) (Real.sqrt_le_one.mpr (live.raw_le i j))
  have h1 := abs_le.mpr (show -s.p (-15872000) ≤ w i-w j ∧ w i-w j ≤ s.p (-15872000)
    by constructor <;> linarith only [live.coeff i,live.coeff j,hw i,hw j])
  have h2 := (mul_le_of_le_one_right (le_min (live.coeff i) (live.coeff j))
    (live.raw_le i j)).trans ((min_le_left _ _).trans (hw i))
  unfold basal birthMetric
  linarith only [hd,h1,h2,s.mono (show (-16000256 : ℤ) ≤ -15872000 by decide),
    s.step_le (show (-15872000 : ℤ) < -14911999 by decide),s.nn (-15872000)]

variable {R : ℝ} {M : ι → ι → ℝ}

theorem coarse_size (hR : s.n ^ ((-1:ℝ)/3) ≤ R) (hu : R ≤ s.p 1 * u) :
    32 * s.p (-14911999) ≤ u := by
  apply le_of_mul_le_mul_left _ (s.positive 1)
  rw [mul_left_comm, s.mul]
  exact (s.step_le (show (1:ℤ)+ -14911999 < -10666667 by decide)).trans
    ((Repair.third s).1.trans (hR.trans hu))

/-- Fresh grids always include the zero field. -/
def plain (z : Z → ι → ℝ) : Option Z → ι → ℝ
  | none => 0
  | some k => z k

theorem diameter_plus {Y : Type} {y : Y → ι → ℝ}
    (live : Live s lift q w raw l r) (hw : ∀ i, w i ≤ s.p (-15872000))
    (ht : M i j ≤ max (basal s w q raw i j) (s.p (-14911999)))
    {c : ℝ} (hc : 1 ≤ c) (hz : ∃ k, M i j ≤ c * |z k i - z k j|)
    (hu : R ≤ s.p 1 * u)
    (e : Match u q (plain y) i j)
    (e' : R ≤ s.n ^ ((-1:ℝ)/3) → Match u q z i j) : M i j ≤ c*u := by
  rcases le_total R (s.n ^ ((-1:ℝ)/3)) with hR | hR
  · obtain ⟨k,hk⟩ := hz
    exact hk.trans (mul_le_mul_of_nonneg_left ((e' hR).diff k) (zero_le_one.trans hc))
  have hp := e.plain none rfl
  have ht' := coarse_size hR hu
  refine ht.trans ((max_le ?_ ?_).trans
    (le_mul_of_one_le_left ((abs_nonneg _).trans hp) hc))
  · linarith only [hp, ht', live.coarse hw i j, s.nn (-14911999)]
  · linarith only [ht', s.nn (-14911999)]

end
end SFM.Sparse
