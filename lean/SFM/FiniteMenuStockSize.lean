module

public import SFM.FiniteMenuParameters
public import SFM.FiniteMenuPrimaryControl
public import SFM.FiniteMenuCapped

/-!
# One size-dependent ceiling for every measurement and public lottery

The stock contains every rational grid power of a possible integer root,
all bounded phase radii and both activation and correction factors.
The public-letter allowance is separate from the length of a transcript.
Any further finite menus can be inserted before saturation.
-/

@[expose] public section
namespace SFM.FiniteMenu
open Finset Kernels Catalogue Parameters
open scoped Classical
noncomputable section

namespace Parameters

def ceiling (n : ℕ) := n^64 + 2 * bands n + 16

def radii (n : ℕ) : Finset ℚ :=
  univ.image fun a : Fin (n^64+1) × Fin (n^4+1) =>
    2^a.1.val * (a.2.val:ℚ) / (n:ℚ)^3

def exponents (n : ℕ) : Finset ℤ := Icc (-(n:ℤ)^64) ((n:ℤ)^64)

def powers (n : ℕ) : Finset ℚ :=
  (range (n+1)).biUnion fun k => (exponents n).image fun i => (k:ℚ)^i

def dyadics (n : ℕ) : Finset ℚ :=
  (range (ceiling n+1)).image fun j => (2:ℚ)^j

def constants (n : ℕ) : Finset ℚ :=
  (powers n ∪ radii n) ∪ (dyadics n ∪ (range (ceiling n+1)).image Trial.dyadic)

theorem radius_mem {n a z : ℕ} (ha : a ≤ n^64) (hz : z ≤ n^4) :
    2^a * (z:ℚ) / (n:ℚ)^3 ∈ constants n :=
  mem_union_left _ (mem_union_right _ (mem_image.mpr
    ⟨(⟨a,Nat.lt_succ_of_le ha⟩,⟨z,Nat.lt_succ_of_le hz⟩),mem_univ _,rfl⟩))

theorem power_mem {n k : ℕ} (hk : k ≤ n) {i : ℤ} (hi : i ∈ exponents n) :
    (k:ℚ)^i ∈ constants n :=
  mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
    ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),mem_image_of_mem _ hi⟩))

theorem factor_mem {n a : ℕ} (ha : a ≤ ceiling n) : (2:ℚ)^a ∈ constants n :=
  mem_union_right _ (mem_union_left _ (mem_image_of_mem _
    (mem_range.mpr (Nat.lt_succ_of_le ha))))

theorem dyad_mem {n a : ℕ} (ha : a ≤ ceiling n) : Trial.dyadic a ∈ constants n :=
  mem_union_right _ (mem_union_right _ (mem_image_of_mem _
    (mem_range.mpr (Nat.lt_succ_of_le ha))))

end Parameters

namespace Global
variable {n : ℕ} (P : Global n)

def fix : Global n :=
  { P with limit := max P.limit (ceiling n), coefficients := P.coefficients ∪ constants n }

def stock : Global n := P.fix.withPilots

def stockAt (n : ℕ) : Global n := (standard n 0).stock

def letters := Parameters.alphabet P.bound n

abbrev Symbol := Fin P.letters

structure Sized (P : Global n) : Prop where
  extent : ceiling n ≤ P.bound
  values : constants n ⊆ P.coefficients

theorem sized_fix : P.fix.Sized :=
  ⟨(le_max_right P.limit (ceiling n)).trans P.fix.limit_le, subset_union_right⟩

theorem sized_stock : P.stock.Sized := ⟨P.sized_fix.extent,P.sized_fix.values⟩

theorem sized_at (n : ℕ) : (stockAt n).Sized := (standard n 0).sized_stock

theorem retained : P.extra ⊆ P.stock.measured :=
  P.fix.extras_retained.trans P.stock.extra_in

theorem retained_minor (k : Fin (n+1)) :
    projections (Addr n) (P.minors k) ⊆ P.stock.measured :=
  (projections_mono (P.fix.minors_retained k)).trans
    ((gather_subset P.stock.minors k).trans P.stock.minors_in)

theorem letters_pos : 0 < P.letters := Parameters.alphabet_pos (Nat.succ_pos _) _

theorem ordinary_letters (hn : 0 < n) : P.bound ≤ P.letters := by
  have h : 1 ≤ Parameters.repeats n := Nat.mul_pos (by decide) (layers_pos hn)
  have hu : P.bound ≤ 4 * P.bound * P.bound :=
    (show P.bound ≤ 4 * P.bound by omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hb : 1 ≤ P.bound := Nat.succ_pos _
  unfold letters Parameters.alphabet
  exact hu.trans (by simpa using pow_le_pow_right₀ (hb.trans hu) h)

theorem fraction {a b : ℕ} (ha : a ≤ P.bound) (hb : b ≤ P.bound) :
    (a:ℚ) / (b:ℚ) ∈ P.numbers := by
  have hc : (a:ℚ) / (b:ℚ) ∈ rationals P.bound := by
    let u : Fin (2*P.bound+1) := ⟨P.bound+a,by omega⟩
    let v : Fin (P.bound+1) := ⟨b,Nat.lt_succ_of_le hb⟩
    refine mem_image.mpr ⟨(u,v), mem_univ _, ?_⟩
    change (((u.val : ℤ) - P.bound : ℤ) : ℚ) / (v.val : ℚ) = _
    simp [u,v]
  exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hc)))

namespace Sized
variable {P} (hs : P.Sized)
include hs

theorem big : n^64 ≤ P.bound :=
  (show n^64 ≤ ceiling n by unfold ceiling; omega).trans hs.extent

theorem finite_power {k : ℕ} (hk : k ≤ 64) (hn : 0 < n) : n^k ≤ P.bound :=
  (Nat.pow_le_pow_right hn hk).trans hs.big

theorem L : layers n ≤ P.bound :=
  (show layers n ≤ ceiling n by unfold ceiling bands; omega).trans hs.extent

theorem R : 16 ≤ P.bound :=
  (show 16 ≤ ceiling n by unfold ceiling; omega).trans hs.extent

theorem k : repeats n ≤ P.bound :=
  (show repeats n ≤ ceiling n by unfold ceiling repeats bands; omega).trans hs.extent

theorem J : bands n ≤ P.bound :=
  (show bands n ≤ ceiling n by unfold ceiling; omega).trans hs.extent

theorem number {a : ℚ} (ha : a ∈ constants n) : a ∈ P.numbers :=
  P.coefficient (hs.values ha)

theorem radius {α ι : Type} {I : BaseField.Instruction α ι} (hc : I.Capped n)
    (t : ℝ) (j : ℕ) (hj : j < (I.pilot t).len) :
    Listed P.numbers ((I.pilot t).radius j) := by
  obtain ⟨a,z,ha,hz,he⟩ := hc.radius t j hj
  refine ⟨_, hs.number (radius_mem ha hz), ?_⟩
  rw [he]
  push_cast
  rfl

theorem factor {a : ℕ} (ha : a ≤ ceiling n) : (2:ℚ)^a ∈ P.numbers :=
  hs.number (factor_mem ha)

theorem dyad {a : ℕ} (ha : a ≤ ceiling n) : Trial.dyadic a ∈ P.numbers :=
  hs.number (dyad_mem ha)

end Sized
end Global

namespace Padding.Size
variable {n : ℕ} (D : Size n)

theorem root_le : D.k ≤ D.m := by
  rw [D.root]
  simpa using Nat.pow_le_pow_right D.pos (show 1 ≤ 32000000 by decide)

theorem stock_power {P : Global D.m} (h : P.Sized) {i : ℤ}
    (hi : i ∈ Parameters.exponents D.m) : Listed P.numbers (D.scale.p i) :=
  ⟨_,h.number (Parameters.power_mem D.root_le hi), (D.rational i).symm⟩

end Padding.Size
end
end SFM.FiniteMenu
