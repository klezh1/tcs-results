module

public import SFM.PriceTransportLayers

/-!
# Moving prices between successive meshes

Every active signature is represented by one actual label. Inactive
ones map to the dummy. The price transported along a child-to-parent
edge is the aggregate of the original prices in that child. The
checking identity for parent maps also handles inactive vertices.
-/

@[expose] public section
namespace SFM.PriceTransport.Travel
open Finset Slab SlabSlack
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pushed (r : ι → Option ι) (g : ι → ℝ) (x : Option ι) :=
  ∑ i, if r i = x then g i else 0

def group (r : ι → Option ι) (g : ι → ℝ) (k : ι) := pushed r g (some k)

def edge (p : ι → Option ι) (y : ι → ℝ) (x : Option ι) :=
  ∑ k, signedPair (some k) (p k) (y k) x

def Refines (p r : ι → Option ι) := ∀ i, (r i).bind p = p i

theorem exchange (p r : ι → Option ι) (h : Refines p r) (g : ι → ℝ) (x : Option ι) :
    edge p (group r g) x = pushed r g x - pushed p g x := by
  have he (i : ι) : (∑ k, signedPair (some k) (p k)
      (if r i = some k then g i else 0) x) =
      (if r i = x then g i else 0) - (if p i = x then g i else 0) := by
    rw [← h i]
    cases hi : r i with
    | none => simp [signedPair]
    | some j =>
      rw [sum_eq_single j]
      · simp only [signedPair, Option.bind_some, ↓reduceIte, eq_comm]
      · intro k _ hk
        simp [signedPair, Ne.symm hk]
      · simp
  simp only [edge, group, pushed]
  rw [← sum_sub_distrib]
  simp_rw [← he]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  unfold signedPair
  split_ifs <;> simp

theorem telescope (r : ℕ → ι → Option ι) (L : ℕ)
    (h₀ : ∀ i, r 0 i = none) (hend : ∀ i, r L i = some i)
    (h : ∀ n < L, Refines (r n) (r (n+1))) (g : ι → ℝ) (x : Option ι) :
    (∑ n ∈ range L, edge (r n) (group (r (n+1)) g) x) = balanced g x := by
  calc
    _ = ∑ n ∈ range L, (pushed (r (n+1)) g x - pushed (r n) g x) :=
      sum_congr rfl fun n hn => exchange _ _ (h n (mem_range.mp hn)) g x
    _ = pushed (r L) g x - pushed (r 0) g x :=
      sum_range_sub (fun n => pushed (r n) g x) L
    _ = _ := by cases x <;> simp [balanced, pushed, h₀, hend]

/-- A scalar error produces a signed pair, hence at most twice
the original ℓ₁ error. -/
theorem error (p : ι → Option ι) (y z : ι → ℝ) :
    (∑ x, |edge p y x - edge p z x|) ≤ 2 * ∑ k, |y k-z k| := by
  have he (x : Option ι) :
      edge p y x - edge p z x = ∑ k, signedPair (some k) (p k) (y k - z k) x := by
    rw [edge, edge, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    unfold signedPair
    split_ifs <;> ring
  simp_rw [he]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun k _ => signedPair_norm _ _ _

def mass (r : ι → Option ι) (g : ι → ℝ) := ∑ k, |group r g k|

def unit (x : ℝ) := if x < 0 then (-1 : ℝ) else 1

theorem unit_mul (x : ℝ) : unit x * x = |x| := by
  unfold unit
  split
  · next h => rw [neg_one_mul, abs_of_neg h]
  · next h => rw [one_mul, abs_of_nonneg (le_of_not_gt h)]

def charge (r : ι → Option ι) (g : ι → ℝ) (i : ι) :=
  augment (fun k => unit (group r g k)) (r i)

theorem charge_abs (r : ι → Option ι) (g : ι → ℝ) (i : ι) : |charge r g i| ≤ 1 := by
  unfold charge
  cases r i with
  | none => simp [augment]
  | some k =>
    simp only [augment, unit]
    split <;> simp

theorem charge_sum (r : ι → Option ι) (g : ι → ℝ) : ∑ i, charge r g i * g i = mass r g := by
  have he (i : ι) :
      charge r g i * g i =
        ∑ k, unit (group r g k) * (if r i = some k then g i else 0) := by
    unfold charge
    cases r i <;> simp [augment, mul_ite]
  simp_rw [he]
  rw [sum_comm]
  unfold mass
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum]
  exact unit_mul (group r g k)

end
end SFM.PriceTransport.Travel
