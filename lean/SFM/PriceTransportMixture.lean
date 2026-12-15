module

public import SFM.PriceTransportExterior
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# A signed pair sampled from a weighted sum of estimates

Choosing the source proportional to its measured cap pays for every
source, even when a coefficient is large on a rare outcome. The cap
depends on the underlying table. No unmeasured expectation is needed
to choose that source. A dummy outcome handles an empty list and
vanishing caps. A positive draw needs no division by its term weight.
-/

@[expose] public section
namespace SFM.PriceTransport
open Finset Slab SlabSlack
open scoped Classical
noncomputable section

variable {Ω I J K : Type*} {ν : SlabSlack.Law Ω}

namespace PairDraw

variable [Fintype K]

/-- Give an arbitrary finite experiment its ordinal outcome index. -/
def make (p : Ω → K → ℝ) (record : Ω → K → ℕ) (l r : Ω → K → I) (c : Ω → K → ℝ) :
    PairDraw Ω I where
  n := Fintype.card K
  prob o j := p o ((Fintype.equivFin K).symm j)
  record o j := record o ((Fintype.equivFin K).symm j)
  left o j := l o ((Fintype.equivFin K).symm j)
  right o j := r o ((Fintype.equivFin K).symm j)
  coeff o j := c o ((Fintype.equivFin K).symm j)

variable (p : Ω → K → ℝ) (record : Ω → K → ℕ) (l r : Ω → K → I) (c : Ω → K → ℝ)

theorem valid_make (hn : ∀ o ∈ ν.support, ∀ j, 0 ≤ p o j)
    (ht : ∀ o ∈ ν.support, ∑ j, p o j = 1) : (make p record l r c).Valid ν := by
  refine ⟨fun o ho _ => hn o ho _, fun o ho => ?_⟩
  exact ((Fintype.equivFin K).symm.sum_comp (p o)).trans (ht o ho)

theorem mean_make [DecidableEq I] (o : Ω) (i : I) :
    (make p record l r c).mean o i = ∑ j, p o j * signedPair (l o j) (r o j) (c o j) i :=
  (Fintype.equivFin K).symm.sum_comp (fun j => p o j * signedPair (l o j) (r o j) (c o j) i)

end PairDraw

namespace Mixture

variable (d : J → PairDraw Ω I) (w M : J → Ω → ℝ)

/-- Include the index and the full branch of the selected measurement. -/
abbrev Tag := Option (Σ j, Fin (d j).n)

variable [Fintype J]
def total (o : Ω) := ∑ j, w j o * M j o

def mass (o : Ω) : Tag d → ℝ
  | none => if total w M o = 0 then 1 else 0
  | some ⟨j, k⟩ => w j o * M j o / total w M o * (d j).prob o k

def coeff (o : Ω) : Tag d → ℝ
  | none => 0
  | some ⟨j, k⟩ => (d j).coeff o k / M j o * total w M o

def left (x : I) (o : Ω) : Tag d → I
  | none => x
  | some ⟨j, k⟩ => (d j).left o k

def right (x : I) (o : Ω) : Tag d → I
  | none => x
  | some ⟨j, k⟩ => (d j).right o k

def mix (x : I) (record : Ω → Tag d → ℕ) : PairDraw Ω I :=
  PairDraw.make (mass d w M) record (left d x) (right d x) (coeff d w M)

structure Valid (ν : SlabSlack.Law Ω) : Prop where
  valid : ∀ j, (d j).Valid ν
  weight : ∀ j o, o ∈ ν.support → 0 ≤ w j o
  cap : ∀ j o, o ∈ ν.support → 0 ≤ M j o

variable {d w M}

theorem Valid.nonneg (h : Valid d w M ν) {o : Ω} (ho : o ∈ ν.support) :
    0 ≤ total w M o :=
  sum_nonneg fun j _ => mul_nonneg (h.weight j o ho) (h.cap j o ho)

theorem Valid.le_total (h : Valid d w M ν) {o : Ω} (ho : o ∈ ν.support) (j : J) :
    w j o * M j o ≤ total w M o :=
  single_le_sum (fun i _ => mul_nonneg (h.weight i o ho) (h.cap i o ho)) (mem_univ j)

theorem Valid.mix (h : Valid d w M ν) (x : I) (record : Ω → Tag d → ℕ) :
    (Mixture.mix d w M x record).Valid ν := by
  apply PairDraw.valid_make
  · rintro o ho (_ | ⟨j,k⟩)
    · rw [mass]
      split <;> simp
    · exact mul_nonneg (div_nonneg (mul_nonneg (h.weight j o ho) (h.cap j o ho))
        (h.nonneg ho)) ((h.valid j).nn o ho k)
  · intro o ho
    rw [Fintype.sum_option, Fintype.sum_sigma]
    simp only [mass, ← mul_sum, fun j => (h.valid j).norm o ho, mul_one, ← sum_div]
    change (if total w M o = 0 then (1 : ℝ) else 0) + total w M o / total w M o = 1
    split
    · next he => simp [he]
    · next he => simp [div_self he]

/-- The raw coefficient can be larger after mixing, but its cost in the
specified distance is always paid by the total cap. -/
theorem Valid.bound (h : Valid d w M ν) (D : I → I → ℝ)
    (hc : ∀ j o, o ∈ ν.support → ∀ k, |(d j).coeff o k| *
      D ((d j).left o k) ((d j).right o k) ≤ M j o)
    (x : I) (record : Ω → Tag d → ℕ) (o : Ω) (ho : o ∈ ν.support)
    (a : Fin (Mixture.mix d w M x record).n) :
    |(Mixture.mix d w M x record).coeff o a| *
      D ((Mixture.mix d w M x record).left o a) ((Mixture.mix d w M x record).right o a) ≤ total w M o := by
  suffices htag : ∀ z : Tag d, |coeff d w M o z| * D (left d x o z) (right d x o z) ≤
      total w M o from htag ((Fintype.equivFin (Tag d)).symm a)
  rintro (_ | ⟨j,k⟩)
  · simpa [coeff] using h.nonneg ho
  · rw [coeff, left, right, abs_mul, abs_div, abs_of_nonneg (h.cap j o ho),
      abs_of_nonneg (h.nonneg ho), mul_right_comm, div_mul_eq_mul_div]
    rcases (h.cap j o ho).eq_or_lt with he | hp
    · simpa [← he] using h.nonneg ho
    · exact mul_le_of_le_one_left (h.nonneg ho) ((div_le_one hp).mpr (hc j o ho k))

theorem coeff_public {j : J} {o : Ω} {k : Fin (d j).n} {a : ℝ}
    (hc : (d j).coeff o k = a * M j o) (hm : M j o ≠ 0) :
    coeff d w M o (some ⟨j,k⟩) = a * total w M o := by
  rw [coeff, hc, mul_div_cancel_right₀ _ hm]

variable [DecidableEq I]

private theorem signed_mul (x y : I) (a b : ℝ) (i : I) :
    signedPair x y (a * b) i = signedPair x y a i * b := by
  unfold signedPair
  split_ifs <;> ring

private theorem contribution (h : Valid d w M ν) {o : Ω} (ho : o ∈ ν.support) (j : J)
    (k : Fin (d j).n) (x i : I) (hz : M j o = 0 → (d j).coeff o k = 0) :
    mass d w M o (some ⟨j,k⟩) * signedPair (left d x o (some ⟨j,k⟩))
      (right d x o (some ⟨j,k⟩)) (coeff d w M o (some ⟨j,k⟩)) i =
      w j o * ((d j).prob o k * (d j).value o k i) := by
  by_cases hm : M j o = 0
  · simp [mass, coeff, PairDraw.value, hz hm, signedPair, hm]
  by_cases hw : w j o = 0
  · simp [mass, hw]
  have ht : 0 < total w M o := (mul_pos ((h.weight j o ho).lt_of_ne (Ne.symm hw))
    ((h.cap j o ho).lt_of_ne (Ne.symm hm))).trans_le (h.le_total ho j)
  rw [mass, left, right, coeff, div_eq_mul_inv _ (M j o), signed_mul, signed_mul, PairDraw.value]
  field_simp

/-- The average after the single draw is the desired sum of the original
means. A zero cap can be skipped when its coefficient is zero. -/
theorem Valid.mean (h : Valid d w M ν)
    (hz : ∀ j o, o ∈ ν.support → M j o = 0 → ∀ k, (d j).coeff o k = 0)
    (x : I) (record : Ω → Tag d → ℕ) (o : Ω) (ho : o ∈ ν.support) (i : I) :
    (Mixture.mix d w M x record).mean o i = ∑ j, w j o * (d j).mean o i := by
  rw [Mixture.mix, PairDraw.mean_make, Fintype.sum_option, Fintype.sum_sigma]
  have hzero : signedPair (left d x o none) (right d x o none) (coeff d w M o none) i = 0 := by
    simp [coeff, signedPair]
  rw [hzero, mul_zero, zero_add]
  refine sum_congr rfl (fun j _ => ?_)
  rw [PairDraw.mean, mul_sum]
  exact sum_congr rfl (fun k _ => contribution h ho j k x i (fun he => hz j o ho he k))

end Mixture
end
end SFM.PriceTransport
