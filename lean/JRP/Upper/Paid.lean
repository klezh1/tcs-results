module

public import JRP.Upper.Lov

/-!
Charging whole orders. One may superpose proposed orders, discard
unneeded requests and combine simultaneous orders. This applies to
the output of either calendar reduction, including its recursive calls.
-/

@[expose] public section

namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {T : ℕ} {A : Finset ι} {g : Series ι}

theorem total_times (T k : ℕ) (x : Table ι) (i : ι) :
    total T (times k x) i = k * total T x i := by
  simp [total, times, scale, mass, mul_sum]

variable [DecidableEq ι]

theorem chrono_const {f : Rate ι} (hf : OK f) : Chrono (fun _ => f) :=
  ⟨fun _ => hf, fun _ _ _ _ _ _ => le_of_eq (Nat.add_comm _ _)⟩

theorem fee_union {f : Rate ι} (hf : OK f) (A B : Finset ι) :
    f (A ∪ B) ≤ f A + f B :=
  le_trans (Nat.le_add_right _ _) (hf.sub A B)

theorem fee_biUnion {α : Type} {f : Rate ι} (hf : OK f) (S : Finset α)
    (W : α → Finset ι) : f (S.biUnion W) ≤ ∑ a ∈ S, f (W a) := by
  induction S using Finset.induction_on with
  | empty => simp [hf.nil]
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact le_trans (fee_union hf _ _) (Nat.add_le_add_left ih _)

theorem paid_cover {α : Type} (hg : Chrono g) {z : ι → ℕ} (S : Finset α)
    (dst : α → ℕ) (W : α → Finset ι)
    (hc : ∀ i ∈ A, ∃ a ∈ S, i ∈ W a ∧ dst a = z i) :
    paid T g A z ≤ ∑ a ∈ S, g (dst a) (W a) := by
  let F (t : ℕ) (a : α) := if dst a = t then W a else ∅
  have hrow (t : ℕ) : crew A z t ⊆ S.biUnion (F t) := by
    intro i hi
    obtain ⟨hi, hit⟩ := mem_filter.mp hi
    obtain ⟨a, ha, hw, he⟩ := hc i hi
    exact mem_biUnion.mpr ⟨a, ha, by simpa [F, he.trans hit] using hw⟩
  calc
    _ ≤ ∑ t ∈ range T, ∑ a ∈ S, g t (F t a) :=
      sum_le_sum fun t _ => le_trans ((hg.ok t).mono (hrow t)) (fee_biUnion (hg.ok t) _ _)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      have e (t : ℕ) : g t (F t a) = if dst a = t then g (dst a) (W a) else 0 := by
        by_cases h : dst a = t
        · simp [F, h]
        · simp [F, h, (hg.ok t).nil]
      simp_rw [e]
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · exact Nat.zero_le _

theorem paid_join (hg : Chrono g) {A B C : Finset ι} {x y z : ι → ℕ}
    (hc : ∀ i ∈ A, (i ∈ B ∧ x i = z i) ∨ (i ∈ C ∧ y i = z i)) :
    paid T g A z ≤ paid T g B x + paid T g C y := by
  unfold paid
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => le_trans ((hg.ok t).mono ?_) (fee_union (hg.ok t) _ _)
  intro i hi
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  rcases hc i hi with ⟨hb, h⟩ | ⟨hc, h⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨hb, h.trans he⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hc, h.trans he⟩)

theorem paid_map (hg : Chrono g) {z : ι → ℕ} (U : ℕ) (e : ℕ → ℕ)
    (hz : ∀ i ∈ A, z i < U) :
    paid T g A (fun i => e (z i)) ≤ paid U (fun t => g (e t)) A z :=
  paid_cover hg (range U) e (crew A z) fun i hi =>
    ⟨z i, mem_range.mpr (hz i hi), mem_filter.mpr ⟨hi, rfl⟩, rfl⟩

variable [Fintype ι]

theorem frac_times (hg : Chrono g) (T k : ℕ) (x : Table ι) :
    frac T g (times k x) = k * frac T g x := by
  unfold frac
  rw [mul_sum]
  exact sum_congr rfl fun t _ => lov_scale (hg.ok t) _ _

theorem paid_charges {α : Type} (hg : Chrono g) {z : ι → ℕ} (K : ℕ) (S : Finset α)
    (dst : α → ℕ) (v : α → Vec ι)
    (hc : ∀ i ∈ A, ∃ a ∈ S, K ≤ v a i ∧ dst a = z i) :
    K * paid T g A z ≤ ∑ a ∈ S, lov (g (dst a)) (v a) := by
  let W (a : α) := A.filter (fun i => K ≤ v a i)
  have hcover (i : ι) (hi : i ∈ A) : ∃ a ∈ S, i ∈ W a ∧ dst a = z i := by
    obtain ⟨a, ha, hv, he⟩ := hc i hi
    exact ⟨a, ha, mem_filter.mpr ⟨hi, hv⟩, he⟩
  apply le_trans (Nat.mul_le_mul_left K (paid_cover hg S dst W hcover))
  rw [mul_sum]
  exact sum_le_sum fun a _ => lov_dominates (hg.ok _) fun _ hi => (mem_filter.mp hi).2

end
end JRP.Upper
