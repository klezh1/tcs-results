module

public import JRP.Relaxation
public import JRP.Lift
public import JRP.Size

/-!
A family with a triple-logarithmic configuration-LP gap. Each request is
a q-set of marks. Its allowed dates form the whole interval from its
first to its last mark. Tests are integral unit-weight coverage features.
-/

@[expose] public section

namespace JRP
open Finset
open scoped Classical
noncomputable section

abbrev Index := Seq × Seq × Seq

def family (q : ℕ) : Finset Index :=
  samples (2*q) ((2*q)^5) (baseD q)

def feature (q : ℕ) (s : Index) : Finset ℕ :=
  sample (2*q) ((2*q)^5) (baseD q) s.1 s.2

def price (q : ℕ) : Price := fee (family q) (feature q)

theorem good_price (q : ℕ) : GoodPrice (price q) := good_fee _ _

theorem baseD_pos {q : ℕ} (hq : 2 ≤ q) : 0 < baseD q := by
  unfold baseD dom
  positivity

theorem family_nonempty {q : ℕ} (hq : 2 ≤ q) : (family q).Nonempty := by
  have hp : (paths (baseD q) (baseD q)).Nonempty :=
    box_nonempty (by intros; exact baseD_pos hq)
  exact hp.product (trials_nonempty (scale_ok hq))

theorem feature_mem {q : ℕ} (hq : 2 ≤ q) {s : Index} (hs : s ∈ family q) :
    feature q s ⊆ Icc 1 (calT q) :=
  sample_mem (scale_ok hq) (mem_product.mp hs).1 (mem_product.mp hs).2

theorem forced_cost {q : ℕ} (hq : 2 ≤ q) {F : Rule} (hF : IsSel q (calT q) F) :
    baseD q * q * (family q).card ≤ 5 * integral (calT q) q (price q) F := by
  unfold integral price
  rw [integral_bill _ _ hF (fun _ h => feature_mem hq h)]
  exact physical_lower hq hF

theorem bounded_plan {q : ℕ} (hq : 2 ≤ q) :
    (∑ z ∈ Icc 1 (calT q), price q (ticket (calT q) q z)) ≤
      3 * (baseD q * q * (family q).card) := by
  refine (fractional_bill (family q) (feature q) (calT q) q).trans ?_
  have hf : ∀ s ∈ family q, (feature q s).card ≤ baseD q + baseD q * (2*q) :=
    fun _ hs => sample_size (scale_ok hq) (mem_product.mp hs).1 (mem_product.mp hs).2
  refine (sum_le_sum hf).trans ?_
  rw [sum_const, Nat.nsmul_eq_mul]
  have h : (family q).card * baseD q ≤ (family q).card * baseD q * q :=
    Nat.le_mul_of_pos_right _ (by omega)
  nlinarith only [h]

/-- There is at least one request with strictly positive singleton fee. -/
theorem paying_atom {q : ℕ} (hq : 2 ≤ q) :
    ∃ X ∈ atoms (calT q) q, 0 < price q {X} := by
  have hf : IsSel q (calT q) leastMark := least_legal (by omega)
  have hp := forced_cost hq hf
  have h1 := card_pos.mpr (family_nonempty hq)
  have h2 := baseD_pos hq
  have ha : 0 < baseD q * q * (family q).card := by positivity
  have hne : integral (calT q) q (price q) leastMark ≠ 0 := by omega
  obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨s, hs⟩ := card_ne_zero.mp hz
  obtain ⟨hs, X, hX, ht⟩ := mem_filter.mp hs
  refine ⟨X, (mem_batch.mp hX).1, card_pos.mpr ?_⟩
  exact ⟨s, mem_filter.mpr ⟨hs, X, mem_singleton_self _, ht⟩⟩

theorem gap_bound {q : ℕ} (hq : 2 ≤ q) {F : Rule} (hF : IsSel q (calT q) F) :
    (q : ℚ) * charge (price q) (uniformPlan (calT q) q (by omega)) ≤
      15 * (integral (calT q) q (price q) F : ℚ) := by
  rw [uniform_cost]
  have h := (bounded_plan hq).trans (Nat.mul_le_mul_left 3 (forced_cost hq hF))
  rw [← mul_assoc, show 3 * 5 = (15 : ℕ) by rfl] at h
  exact_mod_cast h

/-- There is a feasible LP plan of strictly positive cost, and every
integral solution costs at least q/15 times that price. No integrality,
complexity, or oracle theorem is assumed. -/
theorem coverage_gap {q : ℕ} (hq : 2 ≤ q) :
    2*q ≤ calT q ∧ calT q ≤ 2^(2^(2^(20*q))) ∧
    GoodPrice (price q) ∧
    (∀ C : Config (calT q) q, 1 ≤ charge (price q) C) ∧
    (∃ F, IsSel q (calT q) F) ∧
    ∃ C : Config (calT q) q, ∀ F, IsSel q (calT q) F →
      (q : ℚ) * charge (price q) C ≤ 15 * (integral (calT q) q (price q) F : ℚ) := by
  obtain ⟨X, hX, hx⟩ := paying_atom hq
  exact ⟨calT_lower hq, calT_bound hq, good_price q,
    unit_lower (good_price q) hX hx, ⟨leastMark, least_legal (by omega)⟩,
    uniformPlan (calT q) q (by omega), fun _ hF => gap_bound hq hF⟩

end
end JRP
