module

public import SFM.FiniteMenuBound

/-!
# Reading a decision using signs alone

The realization lemma transports a decision constant on each observable
class to a function of the sign vector. The decision can be specified on
a proper set of inputs, for instance when the required addresses are
known to have been paid only on accepted trials.
-/

@[expose] public section
namespace SFM.FiniteMenu

open Finset Kernels
open scoped Classical
noncomputable section

variable {Q Y : Type} {F : Finset (Form Q)} {h : List Q} {a b : Form Q}

def minus (a b : Form Q) := a.combine b 1 (-1)

theorem minus_mem {C : Finset ℚ} (ha : a ∈ F) (hb : b ∈ F)
    (hu : 1 ∈ C) (hv : -1 ∈ C) : minus a b ∈ step F C := mem_step ha hb hu hv

theorem minus_supported (ha : a.Supported h) (hb : b.Supported h) :
    (minus a b).Supported h := Form.combine_supported ha hb _ _

variable [Fintype Q] {x y : Q → ℝ}

@[simp] theorem eval_minus (a b : Form Q) (x : Q → ℝ) :
    (minus a b).eval x = a.eval x - b.eval x := by
  simp only [minus, Form.eval_combine, Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul,
    sub_eq_add_neg]

theorem compare_congr (hm : minus a b ∈ F) (sa : a.Supported h) (sb : b.Supported h)
    (he : observe F x h = observe F y h) : a.eval x ≤ b.eval x ↔ a.eval y ≤ b.eval y := by
  simpa only [eval_minus, sub_nonpos] using (sign_congr hm (minus_supported sa sb) he).2

theorem decoder [Nonempty Y] (P : (Q → ℝ) → Prop) (f : (Q → ℝ) → Y)
    (hc : ∀ x y, P x → P y → observe F x h = observe F y h → f x = f y) :
    ∃ read : Menu.Signs ↥F → Y, ∀ x, P x → read (observe F x h) = f x := by
  let R (v : Menu.Signs ↥F) (x : Q → ℝ) := P x ∧ observe F x h = v
  let read (v : Menu.Signs ↥F) : Y :=
    if h : ∃ x, R v x then f h.choose else Classical.arbitrary Y
  refine ⟨read, fun x hx => ?_⟩
  have he : ∃ y, R (observe F x h) y := ⟨x, hx, rfl⟩
  rw [show read _ = _ from dite_eq_left he]
  exact hc _ _ he.choose_spec.1 hx he.choose_spec.2

/-- Sign-guided absolute value. The result is still an affine expression
on this branch, with no multiplication by measured data. -/
def absolute (ha : a ∈ F) (v : Menu.Signs ↥F) : Form Q :=
  if (v ⟨_, ha⟩).1 then a else a.combine a (-1) 0

omit [Fintype Q] in
theorem absolute_mem {C : Finset ℚ} (ha : a ∈ F) (hu : -1 ∈ C) (hz : 0 ∈ C)
    (v : Menu.Signs ↥F) : absolute ha v ∈ step F C := by
  unfold absolute
  split
  · exact step_subset _ _ ha
  · exact mem_step ha ha hu hz

omit [Fintype Q] in
theorem absolute_supported (ha : a ∈ F) (sa : a.Supported h)
    (v : Menu.Signs ↥F) : (absolute ha v).Supported h := by
  unfold absolute
  split
  · exact sa
  · exact Form.combine_supported sa sa _ _

theorem eval_absolute (ha : a ∈ F) (sa : a.Supported h) (x : Q → ℝ) :
    (absolute ha (observe F x h)).eval x = |a.eval x| := by
  rw [absolute, observe_form ha sa]
  by_cases h : 0 ≤ a.eval x
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (lt_of_not_ge h), Form.eval_combine]

end
end SFM.FiniteMenu
