module

public import SFM.LiveProgressFields

/-!
# Recovering the total centered width from the actual activated families

The same window charges enter the measured scale and the sparse pressure
bound. Each sparse coordinate has its own finite set of folds and windows.
The total amount lost at the last folds is charged to the unmodified
primary list, once for each sparse coordinate.
-/

@[expose] public section
namespace SFM.LiveProgress
open Finset Slab SlabSlack Competitor Widths Lovasz
noncomputable section

variable {α ι σ β Ω E I Z : Type*} {U : Type} {H : U → Type} {W : ∀ i, H i → Type}
  [Fintype α] [Fintype ι] [Fintype σ] [DecidableEq α] [DecidableEq ι]
  [LinearOrder β] {D : Layout α ι σ} {r : α ↪ β} {t : Scale ι}

namespace Frame
variable (A : Frame D r t Ω) [Fintype Z] [Fintype U]

def width (x : ι → ℝ) (o : Ω) :=
  centeredWidth (table D.A (A.V o).f) D.q x

def integral (z : Z → ι → ℝ) (o : Ω) := ∑ i, A.width (z i) o

theorem width_nn (x : ι → ℝ) (o : Ω) : 0 ≤ A.width x o :=
  Lovasz.width_nonneg (table_submodular D.A (A.V o).submodular
    (partition_of_perm D (.refl _)).separate) (by simp [table, (A.V o).normalized]) D.q _

theorem integral_nn (z : Z → ι → ℝ) (o : Ω) : 0 ≤ A.integral z o :=
  sum_nonneg fun i _ => A.width_nn (z i) o

theorem split_integral (x : Z ⊕ U → ι → ℝ) (o : Ω) :
    A.integral x o = A.integral (fun i => x (.inl i)) o +
      A.integral (fun i => x (.inr i)) o := by
  rw [integral, Fintype.sum_sum_type]
  rfl

variable [∀ i, Fintype (H i)] [∀ i j, Fintype (W i j)]
  (z : Z → ι → ℝ) (v : U → ι → ℝ)
  (B : ∀ i j, A.Windows (W i j)) (height : ∀ i, H i → ℝ)
  (b : ∀ i j, W i j → Ω → ℝ)

structure Profile : Prop where
  measurable : ∀ o ∈ A.ν.support,
    A.B o = A.integral z o + ∑ i, ∑ j, (B i j).charge (height i j) o
  nonneg : ∀ o ∈ A.ν.support, ∀ i j k, 0 ≤ b i j k o
  within : ∀ o ∈ A.ν.support, ∀ i,
    (∑ j, ∑ k, b i j k o) ≤ A.width (v i) o
  residual : ∀ o ∈ A.ν.support, ∀ i, A.width (v i) o ≤
    2 * (A.integral z o + ∑ j, ∑ k, b i j k o)
  rounding : ∀ o ∈ A.ν.support, ∀ i j k,
    b i j k o / 2 ≤ 2 * height i j * (B i j).prob k * (B i j).mass k o ∧
    2 * height i j * (B i j).prob k * (B i j).mass k o ≤ b i j k o

namespace Profile
variable {A z v B height b} (P : A.Profile z v B height b)
include P

theorem charge_nn {o : Ω} (ho : o ∈ A.ν.support) (i : U) (j : H i) :
    0 ≤ (B i j).charge (height i j) o := by
  rw [Windows.charge, BaseField.exposed_eq]
  exact sum_nonneg fun k _ =>
    (div_nonneg (P.nonneg o ho i j k) zero_le_two).trans (P.rounding o ho i j k).1

theorem base_le {o : Ω} (ho : o ∈ A.ν.support) : A.integral z o ≤ A.B o := by
  rw [P.measurable o ho]
  exact le_add_of_nonneg_right
    (sum_nonneg fun i _ => sum_nonneg fun j _ => P.charge_nn ho i j)

theorem upper {o : Ω} (ho : o ∈ A.ν.support) : A.B o ≤ A.integral z o + A.integral v o := by
  rw [P.measurable o ho]
  refine add_le_add le_rfl (sum_le_sum fun i _ => le_trans ?_ (P.within o ho i))
  exact sum_le_sum fun j _ => BaseField.exposed_le (height i j) (B i j).prob
    (B i j).mass (b i j) (fun k => (P.rounding o ho i j k).2)

theorem recover {o : Ω} (ho : o ∈ A.ν.support) (i : U) :
    A.width (v i) o ≤ 2 * A.integral z o + 4 * ∑ j, (B i j).charge (height i j) o := by
  have ht : (∑ j, ∑ k, b i j k o) ≤ 2 * ∑ j, (B i j).charge (height i j) o := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => BaseField.integral_le _ _ _ (b i j)
      (fun k => (P.rounding o ho i j k).1)
  linarith only [P.residual o ho i, ht]

theorem lower {o : Ω} (ho : o ∈ A.ν.support) :
    A.integral z o + A.integral v o ≤ (4 + 2 * (Fintype.card U : ℝ)) * A.B o := by
  have ht := sum_le_sum (s := univ) fun i _ => P.recover ho i
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at ht
  have hc := mul_le_mul_of_nonneg_left (P.base_le ho) (Nat.cast_nonneg (α := ℝ) (Fintype.card U))
  change A.integral z o + (∑ i, A.width (v i) o) ≤ _
  linarith only [ht, hc, P.measurable o ho, A.integral_nn z o]

variable [∀ i j, DecidableEq (W i j)] [Fintype I] {J : I → Type*}
  {S : ∀ i, A.Setting (J i)} {h : A.Positive} {s : Budget.Scale} {T : Tests E}

theorem sparse_part (coef : ∀ i, H i → ℝ) (cost : (∑ i, ∑ j, coef i j) ≤ s.p 1)
    (trials : ∀ i j, (B i j).SparseTest s T h S (height i j) (coef i j)) :
    A.SparsePart s T h S (A.integral z) := by
  refine .families (H := Σ i, H i) (W := fun x => W x.1 x.2)
    (fun x => B x.1 x.2) (fun x => height x.1 x.2) (fun x => coef x.1 x.2)
    ?_ ?_ (fun x => trials x.1 x.2)
  · intro o ho
    rw [Fintype.sum_sigma]
    exact (P.measurable o ho).le
  · rw [Fintype.sum_sigma]
    exact cost

end Profile
end Frame
end
end SFM.LiveProgress
