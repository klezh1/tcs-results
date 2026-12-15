module

public import SFM.RestrictionAuditSearchBounds

/-! # Eliminating one real variable with rational coefficients -/

@[expose] public section
namespace SFM.ValueTree.Affine.Search
open Finset Kernels

variable {Q : Type}

scoped instance formCode [Fintype Q] [Encodable Q] : Encodable (Form Q) :=
  Encodable.ofEquiv (ℚ × (Q → ℚ))
    ⟨fun a => (a.constant,a.coeff),fun a => ⟨a.1,a.2⟩,fun _ => rfl,fun _ => rfl⟩

scoped instance formEq [Fintype Q] [Encodable Q] : DecidableEq (Form Q) :=
  Encodable.decidableEqOfEncodable _

abbrev Clause (Q : Type) := Form Q × Bool

def pair (i : Q) (a b : Clause Q) : Clause Q :=
  (a.1.combine b.1 (a.1.coeff i)⁻¹ (-(b.1.coeff i)⁻¹),a.2 || b.2)

variable [Fintype Q]

def holds (a : Clause Q) (x : Q → ℝ) : Prop :=
  bound a.2 0 (a.1.eval x)

noncomputable def endpoint (i : Q) (a : Clause Q) (x : Q → ℝ) :=
  -a.1.eval x / (a.1.coeff i : ℝ)

theorem pair_iff (i : Q) (a b : Clause Q) (x : Q → ℝ) :
    holds (pair i a b) x ↔ bound (a.2 || b.2) (endpoint i a x) (endpoint i b x) := by
  simp only [holds,pair,Form.eval_combine,Rat.cast_inv,Rat.cast_neg]
  have he : (a.1.coeff i : ℝ)⁻¹ * a.1.eval x + -(b.1.coeff i : ℝ)⁻¹ * b.1.eval x =
      endpoint i b x - endpoint i a x := by
    unfold endpoint
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  unfold bound
  split
  · exact sub_pos
  · exact sub_nonneg

variable [DecidableEq Q]

noncomputable def shift (x : Q → ℝ) (i : Q) (y : ℝ) :=
  fun j => x j + if j = i then y else 0

theorem eval_shift (a : Form Q) (x : Q → ℝ) (i : Q) (y : ℝ) :
    a.eval (shift x i y) = a.eval x + (a.coeff i : ℝ) * y := by
  simp [shift,Form.eval,mul_add,Finset.sum_add_distrib,mul_ite,add_assoc]

theorem lower {a : Clause Q} (x : Q → ℝ) {i : Q} (y : ℝ)
    (hi : 0 < a.1.coeff i) :
    holds a (shift x i y) ↔ bound a.2 (endpoint i a x) y := by
  have he : (0 : ℝ) < a.1.coeff i := by exact_mod_cast hi
  rw [holds,eval_shift,endpoint,bound,bound]
  split
  · rw [div_lt_iff₀ he]
    constructor <;> intro h <;> linarith only [h]
  · rw [div_le_iff₀ he]
    constructor <;> intro h <;> linarith only [h]

theorem upper {a : Clause Q} (x : Q → ℝ) {i : Q} (y : ℝ)
    (hi : a.1.coeff i < 0) :
    holds a (shift x i y) ↔ bound a.2 y (endpoint i a x) := by
  have he : (a.1.coeff i : ℝ) < 0 := by exact_mod_cast hi
  rw [holds,eval_shift,endpoint,bound,bound]
  split
  · rw [lt_div_iff_of_neg he]
    constructor <;> intro h <;> linarith only [h]
  · rw [le_div_iff_of_neg he]
    constructor <;> intro h <;> linarith only [h]

theorem fixed {a : Clause Q} (x : Q → ℝ) {i : Q} (y : ℝ)
    (hi : a.1.coeff i = 0) :
    holds a (shift x i y) ↔ holds a x := by simp [holds,eval_shift,hi]

end SFM.ValueTree.Affine.Search
