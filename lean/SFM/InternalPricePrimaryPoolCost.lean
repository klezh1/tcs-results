module

public import SFM.InternalPricePrimaryWork

/-!
# Simultaneous cost of all the refreshed primary attempts

The sum is over the cells selected for refresh before sampling, not
over successful trials. Costs on omitted cells vanish.
-/

@[expose] public section
namespace SFM.LiveProgress.Reset.Design.Pilots
open Finset CenterUpdate RelativeGain BaseField BaseField.Windows FilterMesh FilterPilot
open Widths FiniteMenu FiniteMenu.Catalogue InformationCost InternalPrice
open scoped Classical
noncomputable section

variable {V Ω σ κ α β : Type} [Fintype V] [Fintype Ω] [Fintype κ] [Fintype σ]
  [DecidableEq V] {s : Budget.Scale} {H : Current s V Ω σ κ} {n d A : ℕ} {k : κ}
  [Fintype α] [DecidableEq α] {R : Design H k n d} {P : H.Active α}
  [LinearOrder β] {r : α ↪ β}
  {ν : SlabSlack.Law Ω} {f : Ω → Finset (Fin n) → ℝ}
  {l : List (Finset (Fin n))} {ρ : RestrictionAudit.Labels (Fin n) α}
  {M : Global n} {D : Site ν f M.target l ρ P.layout}
  {U : D.Measurements r (scale P k)}
  (B : R.PrimaryPilots P U) (hA : 0 < A) (i : R.CellSet P U → Fin M.letters)
  (hs : Fintype.card α ≤ n) (changed : R.CellSet P U → Prop)

variable (h : Large s n) (hm : Fintype.card V ≤ n+2) (hu : (A:ℝ) ≤ s.p 65)

include h in
theorem sum_attempts {e : ℤ} (C : R.CellSet P U → Fin (Parameters.repeats n) → ℕ)
    (hc : ∀ a, changed a → ∀ j, (C a j:ℝ) ≤ s.p e * (occupied a).card) :
    ((∑ a ∈ univ.filter changed, ∑ j, C a j : ℕ) : ℝ) ≤ s.p (1 + e) * weight changed := by
  have hv : (Parameters.repeats n : ℝ) ≤ s.p 1 :=
    (le_add_of_nonneg_right zero_le_one).trans h.repetitions
  rw [Nat.cast_sum,weight,mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun j _ => hc a (mem_filter.mp ha).2 j).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,← s.mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (s.nn _)) (Nat.cast_nonneg _)

theorem list_attempts {X : Type} (b : R.CellSet P U → Fin (Parameters.repeats n) → List X) :
    ((univ.filter changed).toList.flatMap (fun a => univ.toList.flatMap (b a))).length =
      ∑ a ∈ univ.filter changed, ∑ j, (b a j).length := by
  simp only [List.length_flatMap,sum_map_toList]

include h hm hu in
theorem length_by_weight : ((B.pool hA i hs changed).length:ℝ) ≤ s.p 137 * weight changed := by
  simp only [pool,List.length_flatMap,sum_map_toList]
  exact sum_attempts changed h _ (fun a _ => B.attempt_length hA i hs h hm hu a)

include h hm hu in
theorem cost_by_weight : (Schedule.cost (B.pool hA i hs changed) n:ℝ) ≤ s.p 149 * weight changed := by
  rw [pool,Install.cost_flat,sum_map_toList]
  simp only [Install.cost_flat,sum_map_toList]
  exact sum_attempts changed h _ (fun a _ => B.attempt_cost hA i hs h hm hu a)

include h hm hu
variable (hk : ((univ.image H.q).card : ℝ) ≤ 863*s.p 31999680)
include hk

theorem pool_length : ((B.pool hA i hs changed).length:ℝ) ≤ s.p 31999825 := by
  refine (B.length_by_weight hA i hs changed h hm hu).trans ?_
  refine (mul_le_mul_of_nonneg_left (weight_bound changed hk) (s.nn _)).trans ?_
  rw [s.mul]
  exact s.mono (by decide)

theorem pool_cost : (Schedule.cost (B.pool hA i hs changed) n:ℝ) ≤ s.p 31999840 := by
  refine (B.cost_by_weight hA i hs changed h hm hu).trans ?_
  refine (mul_le_mul_of_nonneg_left (weight_bound changed hk) (s.nn _)).trans ?_
  rw [s.mul]
  exact s.mono (by decide)

theorem pool_fits (hM : M.Sized) (hc : Parameters.capacity n ≤ M.bound) :
    Schedule.Fits (B.pool hA i hs changed) M := by
  have hl : (B.pool hA i hs changed).length ≤ n :=
    Nat.cast_le.mp ((B.pool_length hA i hs changed h hm hu hk).trans
      ((s.mono (show (31999825:ℤ) ≤ 32000000 by decide)).trans_eq (s.unit.trans R.size)))
  have hp : Schedule.cost (B.pool hA i hs changed) n ≤ n :=
    Nat.cast_le.mp ((B.pool_cost hA i hs changed h hm hu hk).trans
      ((s.mono (show (31999840:ℤ) ≤ 32000000 by decide)).trans_eq (s.unit.trans R.size)))
  refine ⟨lt_of_lt_of_le zero_lt_two h.two,hM,hc,hl.trans (Nat.le_self_pow (by decide) n),
    hp.trans M.ground_le,?_,?_⟩
  · intro J hJ
    obtain ⟨a,_,hv⟩ := List.mem_flatMap.mp hJ
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hv
    exact Install.steps R.size (((B.readiness hA i hs a j).2 J hj).2)
      (B.passes hA i hs h a j J hj)
  · intro J hJ
    obtain ⟨a,_,hv⟩ := List.mem_flatMap.mp hJ
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hv
    exact ((B.readiness hA i hs a j).2 J hj).1

end
end SFM.LiveProgress.Reset.Design.Pilots
