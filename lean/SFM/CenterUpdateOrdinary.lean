module

public import SFM.CenterUpdateFreeze

/-!
# Extending the signed drift across dyadic supports

At every scale extend the drift on the currently uncovered vertices by
a minimum of cones. Consecutive extensions agree outside the lower
support. For their difference one can therefore use a shortcut through
the exterior. The calculation below also pays for the omitted base part
of the distances from the two endpoints to this exterior.
-/

@[expose] public section
namespace SFM.CenterUpdate
open Finset Layers Budget EpochCounts
open scoped Classical
noncomputable section

variable {α Ω ι : Type*} [Fintype Ω] {s : Scale}
    {u : Visit α Ω}

/-- Direct length used in a sparse term. -/
def span (u : Visit α Ω) (r : ℝ) := edge (fun i j => r * u.d i j) u.p

theorem span_pseudo {r : ℝ} (hr : 0 ≤ r) : IsPseudometric (span u r) := by
  refine edge_pseudo ?_ _
  constructor
  · intro i
    rw [u.d_pseudo.self, mul_zero]
  · intro i j
    rw [u.d_pseudo.symm i j]
  · intro i j k
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (u.d_pseudo.triangle i j k) hr

def fullDepth (u : Visit α Ω) (r : ℝ) {E : Finset α} (hE : E.Nonempty) (i : α) :=
  E.inf' hE (span u r i)

def fullTerm (u : Visit α Ω) (r : ℝ) {E : Finset α} (hE : E.Nonempty) :=
  shortcut (span u r) (fullDepth u r hE)

theorem fullDepth_nn {r : ℝ} (hr : 0 ≤ r) {E : Finset α} (hE : E.Nonempty) (i : α) :
    0 ≤ fullDepth u r hE i :=
  le_inf' hE _ (fun j _ => (span_pseudo hr).nonneg i j)

theorem fullTerm_nn {r : ℝ} (hr : 0 ≤ r) {E : Finset α} (hE : E.Nonempty) (i j : α) :
    0 ≤ fullTerm u r hE i j :=
  le_min ((span_pseudo hr).nonneg i j) (add_nonneg (fullDepth_nn hr hE i) (fullDepth_nn hr hE j))

namespace Coefficients

variable (A : Coefficients s u)

def base := edge (offset s A.a u.d) u.p

def direct (r : ℝ) (i j : α) := A.base i j + r * u.d i j

theorem base_pseudo : IsPseudometric A.base :=
  edge_pseudo (offset_pseudo s A.nn u.d_pseudo u.d_le) u.p

theorem direct_pseudo {r : ℝ} (hr : 0 ≤ r) : IsPseudometric (A.direct r) where
  self i := by simp [direct, A.base_pseudo.self, u.d_pseudo.self]
  symm i j := by rw [direct, direct, A.base_pseudo.symm, u.d_pseudo.symm]
  triangle i j k := by
    unfold direct
    linarith only [A.base_pseudo.triangle i j k,
      mul_le_mul_of_nonneg_left (u.d_pseudo.triangle i j k) hr]

theorem base_lower (i j : α) :
    discount s (u.d i j) + A.a i * u.d i j ≤ A.base i j := by
  unfold base edge offset
  exact (add_le_add_right (weight_dominates (u.d_le i j)) _).trans
    (le_add_of_nonneg_right (by positivity))

theorem base_coeff (i j : α) : A.a i * u.d i j ≤ A.base i j :=
  (le_add_of_nonneg_left (discount_nn s (u.d_pseudo.nonneg i j))).trans (A.base_lower i j)

/-- Each nearby exterior witness contributes one base and one scalar
gap. The coefficient difference is paid by the gap itself. -/
theorem near_direct {r : ℝ} (hr : 0 ≤ r) {i j y : α} (hd : u.d i y ≤ 2 * u.d i j) :
    A.direct r i y ≤ 2 * A.base i j + 2 * span u r i y := by
  have h₁ := discount_double s (u.d_pseudo.nonneg i j) hd
  have h₂ := mul_le_mul_of_nonneg_left hd (A.nn i)
  have h₃ := A.base_lower i j
  have h₄ := weight_upper (a := A.a i) (b := A.a y) (u.d_pseudo.nonneg i y)
  have h₅ := (A.lip i y).trans (mul_le_mul_of_nonneg_right
    (s.small (show (-256:ℤ) < 0 by decide)) (abs_nonneg _))
  change discount s (u.d i y) + weight (A.a i) (A.a y) (u.d i y) +
      |u.p i - u.p y| / 16 + r * u.d i y ≤
    2 * A.base i j + 2 * (r * u.d i y + |u.p i - u.p y| / 16)
  linarith only [h₁, h₂, h₃, h₄, h₅, abs_nonneg (u.p i-u.p y),
    mul_nonneg hr (u.d_pseudo.nonneg i y)]

theorem short_outside {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    {E : Finset α} (hE : E.Nonempty) (f : α → ℝ) (hf : ∀ i ∈ E, f i = 0)
    (hl : ∀ i j, |f i - f j| ≤ K * A.direct r i j)
    (i j : α) (hi : fullDepth u r hE i ≤ 2 * (r * u.d i j)) :
    |f i| ≤ K * (2 * A.base i j + 2 * fullDepth u r hE i) := by
  obtain ⟨y, hy, h⟩ := exists_mem_eq_inf' hE (span u r i)
  change fullDepth u r hE i = _ at h
  have hd : u.d i y ≤ 2 * u.d i j := by
    apply le_of_mul_le_mul_left _ hr
    rw [h] at hi
    change r * u.d i y + |u.p i - u.p y| / 16 ≤ _ at hi
    linarith only [hi, abs_nonneg (u.p i-u.p y)]
  rw [h]
  have hh := hl i y
  rw [hf _ hy, sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (A.near_direct hr.le hd) hK)

/-- Estimate (7.4) in the form used by the telescoping proof. -/
theorem via_outside {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    {E : Finset α} (hE : E.Nonempty) (f : α → ℝ) (hf : ∀ i ∈ E, f i = 0)
    (hl : ∀ i j, |f i - f j| ≤ K * A.direct r i j) (i j : α) :
    |f i - f j| ≤ K * (4 * A.base i j + 2 * fullTerm u r hE i j) := by
  have hn := A.base_pseudo.nonneg i j
  have ht := fullTerm_nn (u := u) hr.le hE i j
  by_cases h : r * u.d i j ≤ A.base i j
  · refine (hl i j).trans (mul_le_mul_of_nonneg_left ?_ hK)
    unfold direct
    linarith only [ht, hn, h]
  rcases le_total (span u r i j) (fullDepth u r hE i + fullDepth u r hE j) with he | he
  · refine (hl i j).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [direct, fullTerm, shortcut, min_eq_left he]
    change _ ≤ 4 * A.base i j + 2 * (r * u.d i j + |u.p i - u.p j| / 16)
    linarith only [hn, abs_nonneg (u.p i-u.p j), mul_nonneg hr.le (u.d_pseudo.nonneg i j)]
  · have hsum : fullDepth u r hE i + fullDepth u r hE j ≤ 2 * (r * u.d i j) := by
      have hh : |u.p i - u.p j| / 16 ≤ A.base i j :=
        le_add_of_nonneg_left ((offset_pseudo s A.nn u.d_pseudo u.d_le).nonneg i j)
      change _ ≤ r * u.d i j + |u.p i - u.p j| / 16 at he
      linarith only [hh, he, not_le.mp h]
    have hi := A.short_outside hr hK hE f hf hl i j
      (by linarith only [hsum, fullDepth_nn (u := u) hr.le hE j])
    have hj := A.short_outside hr hK hE f hf hl j i
      (by rw [u.d_pseudo.symm j i]; linarith only [hsum, fullDepth_nn (u := u) hr.le hE i])
    rw [A.base_pseudo.symm j i] at hj
    rw [fullTerm, shortcut, min_eq_right he]
    exact (abs_sub _ _).trans (by linarith only [hi, hj])

end Coefficients

/-- A finite ascending ladder. Only indices through the terminal level
are used. The top support has no members. -/
structure Ladder (α : Type*) where
  last : ℕ
  r : ℕ → ℝ
  exterior : ℕ → Finset α
  positive : ∀ t, 0 < r t
  nonempty : ∀ t, (exterior t).Nonempty
  next : ∀ t, t < last → r (t+1) ≤ 2 * r t
  nested : ∀ t, t < last → exterior t ⊆ exterior (t+1)
  top : ∀ i, i ∈ exterior last

namespace Ladder
variable (L : Ladder α) (A : Coefficients s u) (e : α → ℝ) (η : ℝ)

/-- The state of all greedy support tests when no further edge can be
added. The coefficient η includes the fixed-bit comparison constant. -/
def Quiet : Prop :=
  ∀ t ≤ L.last, ∀ i ∈ L.exterior t, ∀ j ∈ L.exterior t,
    |e i - e j| ≤ η * A.direct (L.r t) i j

def ext (t : ℕ) (i : α) :=
  (L.exterior t).inf' (L.nonempty t) (fun j => e j + η * A.direct (L.r t) i j)

theorem ext_eq (hq : L.Quiet A e η) {t : ℕ} (ht : t ≤ L.last)
    {i : α} (hi : i ∈ L.exterior t) : L.ext A e η t i = e i := by
  refine le_antisymm ?_ (le_inf' _ _ fun j hj => ?_)
  · refine (inf'_le (fun j => e j + η * A.direct (L.r t) i j) hi).trans_eq ?_
    rw [(A.direct_pseudo (L.positive t).le).self, mul_zero, add_zero]
  · linarith only [(abs_sub_le_iff.mp (hq t ht i hi j hj)).1]

theorem ext_le (hη : 0 ≤ η) (t : ℕ) (i j : α) :
    L.ext A e η t i - L.ext A e η t j ≤ η * A.direct (L.r t) i j := by
  obtain ⟨v,hv,h⟩ := exists_mem_eq_inf' (L.nonempty t)
    (fun l => e l + η * A.direct (L.r t) j l)
  have hi := inf'_le (fun l => e l + η * A.direct (L.r t) i l) hv
  unfold ext
  rw [h]
  linarith only [hi, mul_le_mul_of_nonneg_left
    ((A.direct_pseudo (L.positive t).le).triangle i j v) hη]

theorem ext_lip (hη : 0 ≤ η) (t : ℕ) (i j : α) :
    |L.ext A e η t i - L.ext A e η t j| ≤ η * A.direct (L.r t) i j := by
  have hh := L.ext_le A e η hη t j i
  rw [(A.direct_pseudo (L.positive t).le).symm j i] at hh
  exact abs_sub_le_iff.mpr ⟨L.ext_le A e η hη t i j, hh⟩

def change (t : ℕ) (i : α) := L.ext A e η (t+1) i - L.ext A e η t i

theorem change_zero (hq : L.Quiet A e η) {t : ℕ} (ht : t < L.last)
    (i : α) (hi : i ∈ L.exterior t) : L.change A e η t i = 0 := by
  rw [change, L.ext_eq A e η hq ht (L.nested t ht hi), L.ext_eq A e η hq ht.le hi, sub_self]

theorem change_lip (hη : 0 ≤ η) {t : ℕ} (ht : t < L.last) (i j : α) :
    |L.change A e η t i - L.change A e η t j| ≤ 3 * η * A.direct (L.r t) i j := by
  have h₁ : A.direct (L.r (t+1)) i j ≤ 2 * A.direct (L.r t) i j := by
    unfold Coefficients.direct
    linarith only [mul_le_mul_of_nonneg_right (L.next t ht) (u.d_pseudo.nonneg i j),
      A.base_pseudo.nonneg i j]
  rw [change, change, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  linarith only [L.ext_lip A e η hη (t+1) i j, L.ext_lip A e η hη t i j,
    mul_le_mul_of_nonneg_left h₁ hη]

theorem change_paid (hη : 0 ≤ η) (hq : L.Quiet A e η) {t : ℕ} (ht : t < L.last)
    (i j : α) : |L.change A e η t i - L.change A e η t j| ≤
      3 * η * (4 * A.base i j + 2 * fullTerm u (L.r t) (L.nonempty t) i j) :=
  A.via_outside (L.positive t) (by positivity) (L.nonempty t) _ (L.change_zero A e η hq ht)
    (L.change_lip A e η hη ht) i j

variable [Fintype ι] (S : Supports α ι) (K : ℝ)

/-- A witness for every term in the implemented support list. -/
def Covered :=
  ∀ t, t < L.last → ∀ i j,
    fullTerm u (L.r t) (L.nonempty t) i j ≤ K * (A.old S).metric u.p i j

def loss := (2 + (L.last : ℝ) * (3 * (4 + 2 * K))) * η

theorem age (hη : 0 ≤ η) (hq : L.Quiet A e η)
    (h₀ : L.r 0 ≤ s.p (-16000256)) (hc : L.Covered A S K) (i j : α) :
    |e i - e j| ≤ L.loss η K * (A.old S).metric u.p i j := by
  let D := (A.old S).metric u.p i j
  have hb : A.base i j ≤ D := (A.old S).base_le _ _ _
  have aux (t : ℕ) (ht : t ≤ L.last) :
      |L.ext A e η t i - L.ext A e η t j| ≤
        (2 + (t : ℝ) * (3 * (4 + 2 * K))) * η * D := by
    induction t with
    | zero =>
      have h' := (mul_le_mul_of_nonneg_right (h₀.trans (A.lo i)) (u.d_pseudo.nonneg i j)).trans
        (A.base_coeff i j)
      have hu : A.direct (L.r 0) i j ≤ 2 * D := by
        unfold Coefficients.direct
        linarith only [hb, h']
      push_cast
      linarith only [L.ext_lip A e η hη 0 i j, mul_le_mul_of_nonneg_left hu hη]
    | succ t ih =>
      have hp := L.change_paid A e η hη hq ht i j
      have hh := hc t ht i j
      change fullTerm u (L.r t) (L.nonempty t) i j ≤ K * D at hh
      have hl : 4 * A.base i j + 2 * fullTerm u (L.r t) (L.nonempty t) i j ≤
          (4 + 2*K)*D := by linarith only [hh,hb]
      have he := hp.trans (mul_le_mul_of_nonneg_left hl (by positivity))
      unfold change at he
      rw [sub_sub_sub_comm] at he
      have hx := abs_sub_le (L.ext A e η (t+1) i - L.ext A e η (t+1) j)
        (L.ext A e η t i - L.ext A e η t j) 0
      rw [sub_zero, sub_zero] at hx
      push_cast
      linarith only [he, hx, ih (Nat.le_of_succ_le ht)]
  simpa only [L.ext_eq A e η hq le_rfl (L.top i), L.ext_eq A e η hq le_rfl (L.top j),
    loss, D] using aux L.last le_rfl

end Ladder
end
end SFM.CenterUpdate
