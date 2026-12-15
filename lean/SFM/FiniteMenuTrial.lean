module

public import SFM.FiniteMenuDecision
public import SFM.BaseFieldSelection

/-!
# Dyadic activation and trial selection from a common sign list

Each trial compares its measured profile with the integrated mass, then
chooses the first dyadic threshold. Only accepted trials need calibrated
scores. Two layers of affine combinations suffice for all comparisons,
including ties and the case in which no trial is accepted.
-/

@[expose] public section
namespace SFM.FiniteMenu.Trial

open Finset Kernels
open scoped Classical
noncomputable section

variable {Q : Type} {F G : Finset (Form Q)} {C : Finset ℚ} {d r : ℕ}
  {b z : Form Q} {h : List Q}

def dyadic (j : ℕ) : ℚ := 1 / 2 ^ j

def weights (C : Finset ℚ) (d : ℕ) : Finset ℚ :=
  insert 1 (insert (-1) (((range (d+1)).image (fun j => (2 : ℚ) ^ j)) ∪
    ((range (d+1)).image dyadic ∪
      ((range (d+1)) ×ˢ C).image fun e => dyadic e.1 / e.2)))

def menuForms (F : Finset (Form Q)) (C : Finset ℚ) (d : ℕ) :=
  expand F (weights C d) 2

theorem one (C : Finset ℚ) (d : ℕ) : 1 ∈ weights C d := mem_insert_self ..

theorem neg (C : Finset ℚ) (d : ℕ) : -1 ∈ weights C d :=
  mem_insert_of_mem (mem_insert_self ..)

theorem power {j : ℕ} (hj : j ≤ d) (C : Finset ℚ) : (2 : ℚ)^j ∈ weights C d :=
  mem_insert_of_mem (mem_insert_of_mem (mem_union_left _
    (mem_image_of_mem (fun j => (2 : ℚ)^j) (mem_range.mpr (Nat.lt_succ_of_le hj)))))

theorem dyad {j : ℕ} (hj : j ≤ d) (C : Finset ℚ) : dyadic j ∈ weights C d :=
  mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_union_left _
    (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj))))))

theorem divided {j : ℕ} {a : ℚ} (hj : j ≤ d) (ha : a ∈ C) :
    dyadic j / a ∈ weights C d :=
  mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_union_right _
    (mem_image.mpr ⟨(j,a), mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),ha⟩,rfl⟩))))

def scoreForm (M L : Form Q) (a : ℚ) (j : ℕ) : Form Q :=
  M.combine L (dyadic j) (dyadic j / a)

theorem score_mem {M L : Form Q} {a : ℚ} {j : ℕ} (hM : M ∈ F) (hL : L ∈ F)
    (ha : a ∈ C) (hj : j ≤ d) : scoreForm M L a j ∈ step F (weights C d) :=
  mem_step hM hL (dyad hj C) (divided hj ha)

theorem score_supported {M L : Form Q} (sM : M.Supported h) (sL : L.Supported h)
    (a : ℚ) (j : ℕ) : (scoreForm M L a j).Supported h :=
  Form.combine_supported sM sL _ _

variable [Fintype Q] {x y : Q → ℝ}

theorem eval_score (M L : Form Q) (a : ℚ) (d : ℕ) (b z : ℝ) (x : Q → ℝ) :
    (scoreForm M L a (BaseField.roundIndex d b z)).eval x =
      BaseField.activation d b z * (M.eval x + L.eval x / (a : ℝ)) := by
  simp only [scoreForm, Form.eval_combine, dyadic, Rat.cast_div, Rat.cast_one,
    Rat.cast_pow, Rat.cast_ofNat, BaseField.activation]
  simp only [div_eq_mul_inv]
  ring

theorem accept_congr (hg : menuForms F C d ⊆ G) (hb : b ∈ F) (hz : z ∈ F)
    (sb : b.Supported h) (sz : z.Supported h) (he : observe G x h = observe G y h) :
    b.eval x ≤ z.eval x ↔ b.eval y ≤ z.eval y :=
  compare_congr (hg (step_subset _ _ (minus_mem hb hz (one C d) (neg C d)))) sb sz he

theorem threshold_congr (hg : menuForms F C d ⊆ G) (hb : b ∈ F) (hz : z ∈ F)
    (sb : b.Supported h) (sz : z.Supported h) (he : observe G x h = observe G y h)
    (j : ℕ) (hj : j ≤ d) :
    (z.eval x ≤ 2 ^ j * b.eval x ↔ z.eval y ≤ 2 ^ j * b.eval y) := by
  have hm := hg (step_subset _ _ (mem_step hb hz (power hj C) (neg C d)))
  have e := (sign_congr hm (Form.combine_supported sb sz _ _) he).1
  simpa only [Form.eval_combine, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_neg,
    Rat.cast_one, neg_one_mul, ← sub_eq_add_neg, sub_nonneg] using e

theorem activation_congr (hg : menuForms F C d ⊆ G) (hb : b ∈ F) (hz : z ∈ F)
    (sb : b.Supported h) (sz : z.Supported h) (he : observe G x h = observe G y h) :
    BaseField.activation d (b.eval x) (z.eval x) =
      BaseField.activation d (b.eval y) (z.eval y) :=
  BaseField.activation_congr (threshold_congr hg hb hz sb sz he)

/-- The exponent and the acceptance bit can both be read before the
calibration is requested. The exponent is bounded even at invalid inputs. -/
theorem read_activation (hg : menuForms F C d ⊆ G) (hb : b ∈ F) (hz : z ∈ F)
    (sb : b.Supported h) (sz : z.Supported h) :
    ∃ read : Menu.Signs ↥G → Bool × Fin (d+1), ∀ x,
      let out := read (observe G x h)
      (out.1 = true ↔ b.eval x ≤ z.eval x) ∧
      (dyadic out.2.val : ℝ) = BaseField.activation d (b.eval x) (z.eval x) := by
  let f (x : Q → ℝ) : Bool × Fin (d+1) :=
    (decide (b.eval x ≤ z.eval x), ⟨BaseField.roundIndex d (b.eval x) (z.eval x),
      Nat.lt_succ_of_le (BaseField.roundIndex_le ..)⟩)
  obtain ⟨read, hr⟩ := decoder (F := G) (h := h) (fun _ => True) f (by
    intro x y _ _ he
    apply Prod.ext
    · simp only [f, accept_congr hg hb hz sb sz he]
    · exact Fin.ext (BaseField.roundIndex_congr (threshold_congr hg hb hz sb sz he)))
  refine ⟨read, fun x => ?_⟩
  rw [hr x trivial]
  simp [f, dyadic, BaseField.activation]

variable {Z M L : Fin r → Form Q} {a : Fin r → ℚ}

def choice (d : ℕ) (b : Form Q) (Z M L : Fin r → Form Q) (a : Fin r → ℚ) (x : Q → ℝ) :=
  BaseField.select (fun i => b.eval x ≤ (Z i).eval x)
    (fun i => BaseField.activation d (b.eval x) ((Z i).eval x) *
      ((M i).eval x + (L i).eval x / (a i : ℝ)))

/-- Rejected trials do not have to run the pilot that would pay for
their score. Their hypothetical score is never read. -/
theorem selection_congr (hg : menuForms F C d ⊆ G) (hb : b ∈ F) (hz : ∀ i, Z i ∈ F)
    (hm : ∀ i, M i ∈ F) (hl : ∀ i, L i ∈ F) (ha : ∀ i, a i ∈ C)
    (sb : b.Supported h) (sz : ∀ i, (Z i).Supported h)
    (sp : ∀ i, b.eval x ≤ (Z i).eval x → (M i).Supported h ∧ (L i).Supported h)
    (he : observe G x h = observe G y h) :
    choice d b Z M L a x = choice d b Z M L a y := by
  unfold choice
  apply BaseField.select_congr (fun i => accept_congr hg hb (hz i) sb (sz i) he)
  let j := fun i => BaseField.roundIndex d (b.eval x) ((Z i).eval x)
  let P := fun i => scoreForm (M i) (L i) (a i) (j i)
  have mem (i) : P i ∈ step F (weights C d) :=
    score_mem (hm i) (hl i) (ha i) (BaseField.roundIndex_le ..)
  have paid (i) (hi : b.eval x ≤ (Z i).eval x) : (P i).Supported h :=
    score_supported (sp i hi).1 (sp i hi).2 _ _
  have eval₁ (i) : (P i).eval x = BaseField.activation d (b.eval x) ((Z i).eval x) *
      ((M i).eval x + (L i).eval x / (a i : ℝ)) := eval_score ..
  have eval₂ (i) : (P i).eval y = BaseField.activation d (b.eval y) ((Z i).eval y) *
      ((M i).eval y + (L i).eval y / (a i : ℝ)) := by
    rw [← activation_congr hg hb (hz i) sb (sz i) he]
    exact eval_score ..
  intro i k hi hk
  rw [← eval₁ i, ← eval₁ k, ← eval₂ i, ← eval₂ k]
  exact compare_congr (hg (minus_mem (mem i) (mem k) (one C d) (neg C d)))
    (paid i hi) (paid k hk) he

theorem read_selection (hg : menuForms F C d ⊆ G) (hb : b ∈ F) (hz : ∀ i, Z i ∈ F)
    (hm : ∀ i, M i ∈ F) (hl : ∀ i, L i ∈ F) (ha : ∀ i, a i ∈ C)
    (sb : b.Supported h) (sz : ∀ i, (Z i).Supported h) :
    ∃ read : Menu.Signs ↥G → Option (Fin r), ∀ x,
      (∀ i, b.eval x ≤ (Z i).eval x → (M i).Supported h ∧ (L i).Supported h) →
      read (observe G x h) = choice d b Z M L a x :=
  decoder _ _ (fun _ _ sp _ he => selection_congr hg hb hz hm hl ha sb sz sp he)

end
end SFM.FiniteMenu.Trial
