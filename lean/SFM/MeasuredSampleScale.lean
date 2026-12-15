module

public import SFM.MeasuredSampleWidth

/-!
# Total scalar budget on one bin

Active signatures have a single count, so their total projected norm
adds over count groups without cancellation across groups. It may be
much smaller than the sum of the absolute prices of individual labels.
-/

@[expose] public section
namespace SFM.MeasuredSample.Mesh

open Finset SignBase CountSort PriceTransport.Travel
open scoped Classical
noncomputable section

variable {ι β δ κ : Type} [Fintype ι] [DecidableEq ι]
    [LinearOrder β] [LinearOrder δ]
    (r : ι → Option ι) (s : ι ↪ β) (k : ι → ℕ) {f : Table ι}

/-- Every active fiber lies in one group. The dummy is unrestricted. -/
def Concentrated (k : ι → ℕ) (r : ι → Option ι) :=
  ∀ i j a, r i = some a → r j = some a → k i = k j

def occupied (k : ι → ℕ) := univ.image k

omit [DecidableEq ι] in
theorem occupied_mem (i : ι) : k i ∈ occupied k := mem_image_of_mem _ (mem_univ i)

theorem group_diff (y z : ι → ℝ) (a : ι) :
    group r y a - group r z a = group r (fun i => y i - z i) a := by
  simp only [group, pushed, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

theorem mass_le (y : ι → ℝ) : mass r y ≤ ∑ i, |y i| := by
  calc
    _ ≤ ∑ j, ∑ i, |if r i = some j then y i else 0| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      cases he : r i with
      | none => simp
      | some a => simp [apply_ite abs]

theorem mass_distance (y z : ι → ℝ) :
    mass r y ≤ mass r z + ∑ i, |y i - z i| := by
  refine le_trans ?_ (add_le_add le_rfl (mass_le r (fun i => y i - z i)))
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← group_diff]
  linarith only [abs_sub_abs_le_abs_sub (group r y j) (group r z j)]

theorem sector_sum (f : Table ι) (j : ι) :
    ∑ c ∈ occupied k, group r (greedyOn s (sector k c f) univ) j =
      group r (greedyOn (sorted s k) f univ) j := by
  unfold group pushed
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : r i = some j
  · simp only [ite_eq_left hi, sector_price, sum_ite_eq, ite_eq_left (occupied_mem k i)]
  · simp only [ite_eq_right hi, sum_const_zero]

theorem sector_norm (hk : Concentrated k r) (f : Table ι) :
    ∑ c ∈ occupied k, mass r (greedyOn s (sector k c f) univ) =
      mass r (greedyOn (sorted s k) f univ) := by
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sector_sum r s k f j]
  by_cases ex : ∃ i, r i = some j
  · obtain ⟨i,hi⟩ := ex
    have hz (c : ℕ) (_ : c ∈ occupied k) (hc : c ≠ k i) :
        group r (greedyOn s (sector k c f) univ) j = 0 := by
      refine sum_eq_zero fun a _ => ?_
      split
      · next ha =>
        rw [sector_price, ite_eq_right (show k a ≠ c from (hk a i j ha hi) ▸ Ne.symm hc)]
      · rfl
    rw [sum_eq_single_of_mem (k i) (occupied_mem k i)
        (fun c h h' => by rw [hz c h h', abs_zero]),
      sum_eq_single_of_mem (k i) (occupied_mem k i) hz]
  · simp only [group, pushed, ite_eq_right (not_exists.mp ex _), sum_const_zero, abs_zero]

variable [Fintype κ] (M : κ → Finset ι)

/-- Sum of the true benchmarks used to calibrate every occupied group. -/
theorem benchmark_sum (t : Option ι ↪ δ) (hr : Respects M r)
    (hk : Concentrated (count M) r) (hf : IsSubmodular f) (he : f ∅ = 0) :
    let y := greedyOn s f univ
    let E := energy M f y
    let C := occupied (count M)
    (∑ c ∈ C, Bucket.benchmark t (active r (sector (count M) c f))) ≤
      mass r y + 2*E + C.card * (4 * (4 * E * logFactor ι)) := by
  intro y E C
  have hn := (mass_distance r (greedyOn (sorted s (count M)) f univ) y).trans
    (add_le_add le_rfl (sorted_distance s M hf he))
  calc
    _ ≤ ∑ c ∈ C, (mass r (greedyOn s (sector (count M) c f) univ) +
        4 * (4 * E * logFactor ι)) := by
      refine sum_le_sum fun c hc => ?_
      have hg := sector_submodular (count M) c hf
      have hg₀ := sector_empty (count M) c f
      exact (active_cap r t hg hg₀ (isBase_greedyOn s hg hg₀)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (width_sector s c M hr hc hf he) (by norm_num)))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      unfold C
      rw [sector_norm r s _ hk]
      exact add_le_add hn le_rfl

end
end SFM.MeasuredSample.Mesh
