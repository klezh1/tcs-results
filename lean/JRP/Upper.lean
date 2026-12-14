module

public import JRP.Upper.General
public import JRP.Upper.Denominators

/-!
Configuration relaxation for offline submodular joint replenishment.
Each feasible rational configuration plan gives one integral schedule
that works simultaneously for all normalized monotone submodular
rational prices common to every date. Its factor is 128(w+3) when the
smaller of the number of dates and the number of requests is at most
a height-three tower with top exponent w.
-/

@[expose] public section
namespace JRP.Upper
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {T w : ℕ} {A : Finset ι} {lo hi : ι → ℕ}

private theorem whole_price {f : Finset ι → ℚ} {g : Rate ι} {D : ℕ}
    (hg : ∀ S, (g S : ℚ) = D * f S) (z : ι → ℕ) :
    (paid T (fun _ => g) A z : ℚ) = D * payInt T f A z := by
  unfold paid payInt
  rw [Nat.cast_sum, mul_sum]
  exact sum_congr rfl fun t _ => hg _

private theorem fractional_price {f : Finset ι → ℚ} {g : Rate ι} {D K : ℕ} {a : ℕ → ℕ}
    (P : Plan T A lo hi) (hg : ∀ S, (g S : ℚ) = D * f S)
    (ha : ∀ j ∈ P.indices, (a j : ℚ) = K * P.val j) :
    ((∑ j ∈ P.indices, a j * g (P.W j) : ℕ) : ℚ) = K * D * payLP f P := by
  unfold payLP
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.cast_mul, ha j hj, hg]
  ring

/-- Fix the plan and choose a single integral assignment before the price
is specified. Each price is compared with the cost of that same plan. -/
theorem universal_configuration_round [Fintype ι] [DecidableEq ι]
    (hw : min T A.card ≤ 2^(2^(2^w))) (P : Plan T A lo hi) :
    ∃ z : ι → ℕ, (∀ i ∈ A, z i < T ∧ lo i ≤ z i ∧ z i ≤ hi i) ∧
      ∀ f : Finset ι → ℚ, RatOK f → payInt T f A z ≤ 128 * ((w : ℚ)+3) * payLP f P := by
  obtain ⟨a, K, hK, ha, hm⟩ := rational_units P
  obtain ⟨z, hz, hp⟩ := marginal_round (lo := lo) (hi := hi)
    (f := fun p : {g : Rate ι // OK g} => p.val) (fun p => p.property) hw hK hm
    (fun _ _ _ _ h => (units_legal P a h).2)
  refine ⟨z, hz, ?_⟩
  intro f hf
  obtain ⟨g, D, hD, hOK, hg⟩ := price_units hf
  have hint : K * paid T (fun _ => g) A z ≤ 128 * (w+3) * frac T (fun _ => g) (units P a) :=
    hp ⟨g, hOK⟩
  have hprice := hint.trans (Nat.mul_le_mul_left _ (units_price hOK P a))
  have hp' := (Nat.cast_le (α := ℚ)).mpr hprice
  rw [Nat.cast_mul, whole_price hg, Nat.cast_mul, fractional_price P hg ha] at hp'
  have hmul : (0:ℚ) < K * (D : ℚ) := by positivity
  apply le_of_mul_le_mul_left _ hmul
  calc
    _ = K * (D * payInt T f A z) := mul_assoc _ _ _
    _ ≤ _ := hp'
    _ = _ := by
      push_cast
      ring

/-- Specialize the simultaneous bound to one given order price. -/
theorem configuration_round [Fintype ι] [DecidableEq ι] {f : Finset ι → ℚ}
    (hf : RatOK f) (hw : min T A.card ≤ 2^(2^(2^w))) (P : Plan T A lo hi) :
    ∃ z : ι → ℕ, (∀ i ∈ A, z i < T ∧ lo i ≤ z i ∧ z i ≤ hi i) ∧
      payInt T f A z ≤ 128 * ((w : ℚ)+3) * payLP f P := by
  obtain ⟨z, hz, hp⟩ := universal_configuration_round hw P
  exact ⟨z, hz, hp f hf⟩

end
end JRP.Upper
