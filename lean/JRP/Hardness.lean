module

public import JRP.RankCosts
public import JRP.RankComparison
public import JRP.Budget

/-!
Randomized adaptive oracle hardness for a single common matroid rank.
The finite rank axioms are checked on all subsets of the requests.
The formal statement compares with an eligible integral
assignment on the very same hidden instance. The claim about all
finite coin spaces has no restriction on the size of the coin space.
-/

@[expose] public section
namespace JRP.Oracle
open Finset
open scoped Classical
noncomputable section

def queryLimit (q r c d : ℕ) : ℕ := c * (1 + (jobs q r).card + calT q)^d

def publicRank (q r : ℕ) : Fee := rankFee (reference q r)
def hiddenRank (q r : ℕ) (l : Placement) : Fee := rankFee (secret q r l)

/-- A policy must be feasible on every hidden labeling. It need not
be correct or feasible under the comparison fee. -/
def feasibleOn {α : Type} (q r Q : ℕ) (R : Finset α) (P : α → Policy) : Prop :=
  ∀ l ∈ labels (jobs q r), ∀ i ∈ R, eligible q r (output q r Q (P i) (hiddenRank q r l))

def expense (q r Q : ℕ) (P : Policy) (f : Fee) : ℕ :=
  cost q r f (output q r Q P f)

/-- A fixed hidden fee defeats the given randomized algorithm. The same
fee certifies the probability and the expected-cost lower bounds. -/
theorem fixed_budget {q r Q : ℕ} (hq : 2 ≤ q) (hr : 0 < r)
    (hb : 2 * (Q + calT q) * ((family q).card * calT q) ≤ 2^r)
    {α : Type} (R : Finset α) (P : α → Policy)
    (hv : feasibleOn q r Q R P) :
    ∃ l ∈ labels (jobs q r),
      let f := hiddenRank q r l
      rankAxioms f ∧ eligible q r l ∧ (∀ z, eligible q r z → 0 < cost q r f z) ∧
      R.card ≤ 2 * (R.filter (fun i => q * cost q r f l ≤ 60 * expense q r Q (P i) f)).card ∧
      q * R.card * cost q r f l ≤ 120 * ∑ i ∈ R, expense q r Q (P i) f := by
  obtain ⟨l, hl, hcoins⟩ := many_coins R P (labels_nonempty hq)
    (fun _ hs => rank_query_bound hq hs) hb
  let f := hiddenRank q r l
  let agree (i : α) :=
    ∀ S ∈ observed q r Q (P i) (publicRank q r), publicRank q r S = f S
  have he (i : α) (hi : i ∈ R) (ha : agree i) :
      q * ecost q r ≤ 5 * expense q r Q (P i) f := by
    have hz : eligible q r (output q r Q (P i) (publicRank q r)) := by
      rw [same_output ha]
      exact hv l hl i hi
    unfold expense
    rw [← same_cost ha]
    exact rank_public_cost hq hr hz
  have hc : cost q r f l ≤ 12 * ecost q r := rank_secret_cost hq l
  refine ⟨l, hl, rank_ok (secret_good _ _ _), label_ok hl, fun _ hz => rank_secret_pos hq hr hl hz, ?_, ?_⟩
  · refine hcoins.trans (Nat.mul_le_mul_left _ ?_)
    change (∑ i ∈ R, ind (agree i)) ≤
      (R.filter (fun i => q * cost q r f l ≤ 60 * expense q r Q (P i) f)).card
    have hfilter : (∑ i ∈ R, ind (agree i)) = (R.filter agree).card := by
      calc
        _ = ∑ i ∈ R with agree i, (1:ℕ) := by
          rw [sum_filter]
          apply sum_congr rfl
          intro i _
          by_cases h : agree i <;> simp [ind, h]
        _ = _ := by simp
    rw [hfilter]
    apply card_le_card
    intro i hi
    obtain ⟨hi, ha⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi, ?_⟩
    calc
      _ ≤ q * (12 * ecost q r) := Nat.mul_le_mul_left q hc
      _ = 12 * (q * ecost q r) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left 12 (he i hi ha)).trans_eq (by ring)
  · exact average_ratio R agree (fun i => expense q r Q (P i) f) _ _ _ hcoins he hc

/-- For every polynomial query bound, every q ≥ 2 admits a full-interval
matroid-rank instance with T ≤ 2^(2^(2^(20q))) and at least T requests. Each adaptive
strategy making that many queries has expected cost at least q/120
times some eligible integral schedule on one fixed hidden instance. -/
theorem oracle_lower {q : ℕ} (hq : 2 ≤ q) (c d : ℕ) :
    ∃ r : ℕ, 0 < r ∧ 2*q ≤ calT q ∧ calT q ≤ (jobs q r).card ∧
      calT q ≤ 2^(2^(2^(20*q))) ∧
      (labels (jobs q r)).Nonempty ∧
      ∀ {α : Type} (R : Finset α), R.Nonempty → ∀ P : α → Policy,
        let Q := queryLimit q r c d
        feasibleOn q r Q R P →
        ∃ l ∈ labels (jobs q r),
          let f := hiddenRank q r l
          rankAxioms f ∧ eligible q r l ∧ (∀ z, eligible q r z → 0 < cost q r f z) ∧
          R.card ≤ 2 * (R.filter (fun i =>
            q * cost q r f l ≤ 60 * expense q r Q (P i) f)).card ∧
          q * R.card * cost q r f l ≤ 120 * ∑ i ∈ R, expense q r Q (P i) f := by
  obtain ⟨r, hr, hb⟩ := enough_copies q c d
  refine ⟨r, hr, calT_lower hq, enough_jobs hq hr, calT_bound hq, labels_nonempty hq, ?_⟩
  intro α R _ P Q hv
  exact fixed_budget hq hr hb R P hv

end
end JRP.Oracle
