module

public import JRP.Transcript
public import JRP.Labels

/-!
Interchange the uniform choices of a hidden labeling and a coin string.
The result is one fixed hidden instance on which at least half the
coin strings have their complete public transcript and cost preserved.
-/

@[expose] public section
namespace JRP.Oracle
open Finset
open scoped Classical
noncomputable section

theorem failure_average {α : Type} (R : Finset α) {L : Finset Placement}
    (hl : L.Nonempty) (agree : α → Placement → Prop)
    (hh : ∀ i ∈ R, 2 * (∑ l ∈ L, ind (¬agree i l)) ≤ L.card) :
    ∃ l ∈ L, R.card ≤ 2 * (∑ i ∈ R, ind (agree i l)) := by
  have hg (i : α) (hi : i ∈ R) : L.card ≤ 2 * (∑ l ∈ L, ind (agree i l)) := by
    have h : (∑ l ∈ L, ind (agree i l)) + (∑ l ∈ L, ind (¬agree i l)) = L.card := by
      rw [← sum_add_distrib]
      refine Eq.trans (b := ∑ _l ∈ L, (1 : ℕ)) ?_ (by simp)
      apply sum_congr rfl
      intro l _
      by_cases ha : agree i l <;> simp [ind, ha]
    have hi' := hh i hi
    omega
  have hs := sum_le_sum hg
  rw [sum_const, Nat.nsmul_eq_mul, mul_comm, ← mul_sum, sum_comm] at hs
  by_contra hn
  have hlt (l : Placement) (h : l ∈ L) :
      2 * (∑ i ∈ R, ind (agree i l)) < R.card := by
    exact Nat.lt_of_not_ge (fun hc => hn ⟨l, h, hc⟩)
  have hc := sum_lt_sum_of_nonempty hl hlt
  rw [sum_const, Nat.nsmul_eq_mul, ← mul_sum] at hc
  exact (not_lt_of_ge hs) hc

theorem many_coins {q r Q : ℕ} {α : Type} (R : Finset α) (P : α → Policy)
    {f : Fee} {g : Placement → Fee} {L : Finset Placement} {K : ℕ}
    (hl : L.Nonempty)
    (hprob : ∀ S ⊆ jobs q r, 2^r * countBad L f g S ≤ K * L.card)
    (hbudget : 2 * (Q + calT q) * K ≤ 2^r) :
    ∃ l ∈ L, R.card ≤ 2 * (∑ i ∈ R, ind (∀ S ∈ observed q r Q (P i) f, f S = g l S)) :=
  failure_average R hl _ (fun i _ => few_failures (P i) hprob hbudget)

/-- A single eligible schedule has small cost compared to the average
when the expensive public outcomes include at least half the coins. -/
theorem average_ratio {α : Type} (R : Finset α) (agree : α → Prop)
    (expense : α → ℕ) (e q cheap : ℕ)
    (hhalf : R.card ≤ 2 * (∑ i ∈ R, ind (agree i)))
    (hexp : ∀ i ∈ R, agree i → q * e ≤ 5 * expense i)
    (hcheap : cheap ≤ 12 * e) :
    q * R.card * cheap ≤ 120 * (∑ i ∈ R, expense i) := by
  have h (i : α) (hi : i ∈ R) : q * e * ind (agree i) ≤ 5 * expense i := by
    by_cases ha : agree i
    · simpa [ind, ha] using hexp i hi ha
    · simp [ind, ha]
  have hs := sum_le_sum h
  rw [← mul_sum, ← mul_sum] at hs
  calc
    _ ≤ q * (2 * (∑ i ∈ R, ind (agree i))) * (12 * e) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hhalf) hcheap
    _ = 24 * (q * e * (∑ i ∈ R, ind (agree i))) := by ring
    _ ≤ 24 * (5 * (∑ i ∈ R, expense i)) := Nat.mul_le_mul_left _ hs
    _ = _ := by ring

theorem enough_jobs {q r : ℕ} (hq : 2 ≤ q) (hr : 0 < r) :
    calT q ≤ (jobs q r).card := by
  obtain ⟨X, hX, _⟩ := paying_atom hq
  have hn : 0 < (atoms (calT q) q).card := card_pos.mpr ⟨_, hX⟩
  unfold jobs copies
  rw [card_product, card_range]
  exact (Nat.le_mul_of_pos_right _ (show 0 < q*r*((family q).card+1) by positivity)).trans
    (Nat.le_mul_of_pos_left _ hn)

end
end JRP.Oracle
