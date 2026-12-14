module

public import JRP.OracleDefs

/-!
A deterministic bounded-query protocol may choose every next set after
seeing all previous answers. A fixed coin outcome determines one such
protocol. A protocol can pad an early stop with empty queries.
-/

@[expose] public section
namespace JRP.Oracle
open Finset
open scoped Classical
noncomputable section

structure Policy where
  ask : List ℕ → Finset Job
  finish : List ℕ → Placement

/-- Query sets are intersected with the ground set of the instance. -/
def askOn (q r : ℕ) (P : Policy) (h : List ℕ) : Finset Job :=
  P.ask h ∩ jobs q r

def history (q r : ℕ) (P : Policy) (f : Fee) : ℕ → List ℕ
  | 0 => []
  | i+1 => let h := history q r P f i
           f (askOn q r P h) :: h

def output (q r Q : ℕ) (P : Policy) (f : Fee) : Placement :=
  P.finish (history q r P f Q)

/-- Include the orders in the output even if the algorithm never queried them. -/
def observed (q r Q : ℕ) (P : Policy) (f : Fee) : Finset (Finset Job) :=
  (range Q).image (fun i => askOn q r P (history q r P f i)) ∪
    (Icc 1 (calT q)).image (order q r (output q r Q P f))

theorem obs_size (q r Q : ℕ) (P : Policy) (f : Fee) :
    (observed q r Q P f).card ≤ Q + calT q := by
  unfold observed
  refine (card_union_le _ _).trans ?_
  refine Nat.add_le_add (card_image_le.trans_eq (card_range Q)) (card_image_le.trans ?_)
  rw [Nat.card_Icc]
  omega

theorem obs_sub {q r Q : ℕ} {P : Policy} {f : Fee} {S : Finset Job}
    (h : S ∈ observed q r Q P f) : S ⊆ jobs q r := by
  obtain h | h := mem_union.mp h
  · obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact inter_subset_right
  · obtain ⟨t, _, rfl⟩ := mem_image.mp h
    exact filter_subset _ _

theorem same_output {q r Q : ℕ} {P : Policy} {f g : Fee}
    (h : ∀ S ∈ observed q r Q P f, f S = g S) :
    output q r Q P f = output q r Q P g := by
  have he : ∀ i ≤ Q, history q r P f i = history q r P g i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hq := h (askOn q r P (history q r P f i))
        (mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hi)))
      simp only [history, ← ih (by omega), hq]
  exact congrArg P.finish (he Q le_rfl)

theorem same_cost {q r Q : ℕ} {P : Policy} {f g : Fee}
    (h : ∀ S ∈ observed q r Q P f, f S = g S) :
    cost q r f (output q r Q P f) = cost q r g (output q r Q P g) := by
  rw [← same_output h]
  exact sum_congr rfl (fun _ ht => h _ (mem_union_right _ (mem_image_of_mem _ ht)))

/-- Averaging is over a common list of labelings fixed before the protocol.
The hypothesis controls a single arbitrary query set. -/
theorem few_failures {q r Q : ℕ} (P : Policy) {f : Fee} {g : Placement → Fee}
    {L : Finset Placement} {K : ℕ}
    (hprob : ∀ S ⊆ jobs q r, 2^r * countBad L f g S ≤ K * L.card)
    (hbudget : 2 * (Q + calT q) * K ≤ 2^r) :
    2 * (∑ l ∈ L, ind (¬ ∀ S ∈ observed q r Q P f, f S = g l S)) ≤ L.card := by
  let O := observed q r Q P f
  let fail := fun l => ¬ ∀ S ∈ O, f S = g l S
  have h1 : (∑ l ∈ L, ind (fail l)) ≤ ∑ S ∈ O, countBad L f g S := by
    unfold countBad
    rw [sum_comm]
    apply sum_le_sum
    intro l _
    by_cases hh : fail l
    · have hm : ∃ S ∈ O, f S ≠ g l S := by
        unfold fail at hh
        by_contra hnone
        apply hh
        intro S hs
        by_contra hn
        exact hnone ⟨S, hs, hn⟩
      obtain ⟨S, hs, hn⟩ := hm
      refine le_trans ?_ (single_le_sum (f := fun X => ind (f X ≠ g l X))
        (fun _ _ => Nat.zero_le _) hs)
      simp [ind, hh, hn]
    · simp [ind, hh]
  have h2 : 2^r * (∑ S ∈ O, countBad L f g S) ≤ (Q + calT q) * K * L.card := by
    rw [mul_sum]
    refine (sum_le_sum (fun S hS => hprob S (obs_sub hS))).trans ?_
    rw [sum_const, Nat.nsmul_eq_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (obs_size _ _ _ _ _))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
  calc
    _ = 2 * (2^r * (∑ l ∈ L, ind (fail l))) := by rw [mul_left_comm]
    _ ≤ 2 * ((Q + calT q) * K * L.card) :=
      Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_left _ h1).trans h2)
    _ ≤ 2^r * L.card := by
      rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hbudget

end
end JRP.Oracle
