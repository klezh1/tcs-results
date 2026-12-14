module

public import JRP.Cell
public import JRP.Probe
public import JRP.Deletion
public import JRP.Weight

/-!
The random selector theorem over an explicit finite probability space.
The points are pairs of integer tables. Every point has the same weight.
All expectations are expressed as sums after clearing denominators.
-/

@[expose] public section
namespace JRP
open Finset
open scoped Classical
noncomputable section

def value (m B q : ℕ) (F : Rule) (t : Seq × Seq) : ℕ :=
  (scores q (dom m B) F (marks m B t.1 t.2) m (terminal m B t.2)).card

private def fresh (m B q : ℕ) (F : Rule) (j : ℕ) (t : Seq × Seq) : ℕ :=
  (inc q (dom m B) F (marks m B t.1 t.2) j (terminal m B t.2)).card

private def bad (m B q : ℕ) (F : Rule) (j l : ℕ) (t : Seq × Seq) : ℕ :=
  ind (hit q (dom m B) F (marks m B t.1 t.2) j l (marks m B t.1 t.2 (l+1)))

private def cell (m B q : ℕ) (F : Rule) (j l : ℕ) (t : Seq × Seq) : ℕ :=
  ind (hit q (dom m B) F (marks m B t.1 t.2) j l (terminal m B t.2))

theorem valid_trial {m B : ℕ} (hB : 2 ≤ B) {t : Seq × Seq}
    (ht : t ∈ trials m B) :
    Valid m (dom m B) (marks m B t.1 t.2) (terminal m B t.2) :=
  valid_draw hB (mem_product.mp ht).1 (mem_product.mp ht).2

theorem trials_nonempty {m B : ℕ} (hB : 2 ≤ B) : (trials m B).Nonempty := by
  have huv : (us m).Nonempty := box_nonempty (by intros; unfold widths; positivity)
  have hb : 0 < B := by omega
  have hvv : (vs m B).Nonempty := box_nonempty (by intros; positivity)
  exact huv.product hvv

private theorem loss_at (m B q : ℕ) (F : Rule) (j : ℕ) (hB : 2 ≤ B) :
    B * (∑ l ∈ Ioo j (m-1), (l-j) * ∑ t ∈ trials m B, bad m B q F j l t) ≤
      B * (4 * ∑ t ∈ trials m B, fresh m B q F j t) +
        2 * m^3 * (trials m B).card := by
  apply later_charge m B j _ _ _ (fun l => ∑ t ∈ trials m B, cell m B q F j l t)
  · intro l hl
    rw [mem_Ioo] at hl
    unfold trials
    rw [sum_product, sum_product, mul_sum, mul_sum, card_product]
    have hs := sum_le_sum (s := us m) (fun u hu =>
      probe_swap (q := q) (F := F) hB hu hl.1 (show l+1 < m by omega))
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at hs
    rw [show 2 * m * ((us m).card * (vs m B).card) =
      (us m).card * (2 * m * (vs m B).card) by ring]
    exact hs
  · intro l hl
    rw [mem_Ioo] at hl
    unfold trials
    rw [sum_product_right, sum_product_right, mul_sum]
    exact sum_le_sum (fun v hv =>
      cell_bound (q := q) (F := F) hB hv hl.1 (show l+1 < m by omega))

private theorem all_loss (m B q : ℕ) (F : Rule) (hB : 2 ≤ B) :
    B * (∑ t ∈ trials m B, ∑ j ∈ range m, ∑ l ∈ Ioo j (m-1),
      (l-j) * bad m B q F j l t) ≤
      B * (4 * ∑ t ∈ trials m B, value m B q F t) + 2 * m^4 * (trials m B).card := by
  have hh := sum_le_sum (s := range m) (fun j _ => loss_at m B q F j hB)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, card_range,
      ← mul_sum, ← mul_sum, ← mul_sum] at hh
  have hscore : (∑ j ∈ range m, ∑ t ∈ trials m B, fresh m B q F j t)
      ≤ ∑ t ∈ trials m B, value m B q F t := by
    rw [sum_comm]
    exact sum_le_sum (fun _ _ => telescope_inc)
  rw [sum_comm]
  calc
    _ = B * (∑ j ∈ range m, ∑ l ∈ Ioo j (m-1),
        (l-j) * ∑ t ∈ trials m B, bad m B q F j l t) := by
      congr 1
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ _ := hh.trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hscore)) (by exact le_of_eq (by ring)))

/-- Finite version of the selector inequality before setting the scale. -/
theorem unscaled_selector {m B q : ℕ} {F : Rule} (hB : 2 ≤ B)
    (hF : IsSel q (dom m B) F) :
    B * ((m+1) * (trials m B).card) ≤
      B * (q * (trials m B).card + 5 * ∑ t ∈ trials m B, value m B q F t) +
        2 * m^4 * (trials m B).card := by
  have h := sum_le_sum (s := trials m B) (fun t ht => deletion hF (valid_trial hB ht))
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, sum_add_distrib,
      sum_const, nsmul_eq_mul, Nat.cast_id] at h
  have hm := Nat.mul_le_mul_left B h
  have hl := all_loss m B q F hB
  unfold value bad at *
  nlinarith only [hm, hl]

/-- Every selector of a date in the hull of each q-subset sees at least
q/5 distinct outputs on average before the probe. The averaging set is
nonempty and independent of the selector. -/
theorem selector_lower {q : ℕ} (hq : 2 ≤ q) {F : Rule}
    (hF : IsSel q (dom (2*q) ((2*q)^5)) F) :
    q * (trials (2*q) ((2*q)^5)).card ≤
      5 * ∑ t ∈ trials (2*q) ((2*q)^5), value (2*q) ((2*q)^5) q F t := by
  have hm : 2 ≤ 2*q := by omega
  have hp : 0 < (2*q)^4 := by positivity
  have he : 2 * (2*q)^4 ≤ (2*q)^5 := by
    rw [pow_succ (2*q) 4, mul_comm ((2*q)^4)]
    exact Nat.mul_le_mul_right _ hm
  have hB : 2 ≤ (2*q)^5 := by omega
  have h := unscaled_selector hB hF
  have hs := Nat.mul_le_mul_right (trials (2*q) ((2*q)^5)).card he
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*q)^5 by omega)
  nlinarith only [h, hs]

end
end JRP
