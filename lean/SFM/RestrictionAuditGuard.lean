module

public import SFM.FilterBirthRule

/-!
# Polynomial fuel for pre-birth checks

Count every registered edge, including repetitions, and each label's
first encounter with either fixed bit, separately at each scale. A
failed row that did not fail before forces one of these lists to grow.
No posterior discretization or bound on the number of rows is used.
-/

@[expose] public section
namespace SFM.RestrictionAudit.Guard
open Finset InformationCost Prior Budget FilterBirth
open scoped Classical
noncomputable section

variable {I L Q σ ε : Type} [Fintype I] [Fintype L]
    (X : L → I → Bool) (c : Bool → L) (n : ℕ)
    (D : Source I Q σ ε) (r : State I Q σ)

def edgeList (d : ℝ) :=
  (rowGraph X (D.now r).weight d ((D.now r).time+1)).val

def encountered (d : ℝ) (b : Bool) :=
  univ.filter fun j => ∃ k, k ≤ (D.now r).time ∧ rowEligible X ((D.now r).weight k) d j (c b)

def load (d : ℝ) :=
  (edgeList X D r d).length + (encountered X c D r d false).card +
    (encountered X c D r d true).card

def count := ∑ l : Levels n, load X c D r (unit l)

def remaining := n^10 - count X c n D r

def slots (L : Type) [Fintype L] (n : ℕ) :=
  Fintype.card (Levels n) * (capacity L + 2 * Fintype.card L)

theorem count_le : count X c n D r ≤ slots L n := by
  have ht (d) : load X c D r d ≤ capacity L + 2 * Fintype.card L := by
    have hh := Crossing.insertion_bound
      (rowGraph X (D.now r).weight d ((D.now r).time+1)).property
    rw [card_univ] at hh
    exact (Nat.add_le_add (Nat.add_le_add hh (card_le_univ _))
      (card_le_univ _)).trans_eq (by unfold capacity; ring)
  simpa only [count, slots, sum_const, card_univ, smul_eq_mul] using
    (sum_le_sum (s := univ) (fun l : Levels n => fun _ => ht (unit l)))

theorem slots_le (L : Type) [Fintype L] {n : ℕ} (hn : 2 ≤ n)
    (hL : Fintype.card L ≤ 2*n) : slots L n ≤ n^10 := by
  have hl : 2 * Fintype.card (Levels n) ≤ 3 * n^3 := by
    simp only [Levels, Fintype.card_fin]
    have h := Nat.log_le_self 2 (n^3)
    have hh := Nat.pow_le_pow_left hn 3
    omega
  have hcap : capacity L ≤ 16 * n^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hL)
      ((Nat.log_le_self 2 (Fintype.card L)).trans hL)).trans_eq (by ring)
  have h₁ : capacity L + 2 * Fintype.card L ≤ 20 * n^2 := by
    have := Nat.pow_le_pow_right (show 0 < n by omega) (show 1 ≤ (2:ℕ) by decide)
    rw [pow_one] at this
    omega
  have h₂ : 2 * slots L n ≤ 60 * n^5 := by
    rw [slots, ← mul_assoc]
    exact (Nat.mul_le_mul hl h₁).trans_eq (by ring)
  have h₃ : 30 ≤ n^5 := le_trans (by decide) (Nat.pow_le_pow_left hn 5)
  exact (show slots L n ≤ 30 * n^5 by omega).trans
    ((Nat.mul_le_mul_right _ h₃).trans_eq (by rw [← pow_add]))

theorem count_small {s : Scale} {C N : ℕ} (h : Bounds s L n C N) :
    count X c n D r ≤ n^2 := by
  have he := (FilterBirth.union_cost h).trans (s.mono (show (32000001 : ℤ) ≤ 32000000 + 32000000 by decide))
  rw [← s.mul, s.unit, h.actual, ← sq] at he
  refine (count_le X c n D r).trans ?_
  unfold slots capacity
  unfold Information.Journal.size at he
  exact_mod_cast he

variable {D r} {u : State I Q σ}

/-- The record through the older boundary, including its own posterior,
is a prefix of the record through the newer boundary. -/
def Extends (D : Source I Q σ ε) (r u : State I Q σ) :=
  (D.now r).time ≤ (D.now u).time ∧
  ∀ j ≤ (D.now r).time, (D.now r).weight j = (D.now u).weight j

private theorem suffix {a b : ℕ} {W V : ℕ → I → ℝ} (d : ℝ)
    (h : a ≤ b) (he : ∀ j < a, W j = V j) :
    ∃ A, (rowGraph X V d b).val = A ++ (rowGraph X W d a).val := by
  induction b, h using Nat.le_induction with
  | base =>
    have heq : rowGraph X W d a = rowGraph X V d a := by
      induction a with
      | zero => rfl
      | succ a ih =>
        apply Subtype.ext
        simp only [rowGraph, ih (fun j hj => he j (Nat.lt_succ_of_lt hj)),
          he a (Nat.lt_succ_self _)]
    exact ⟨[], by rw [heq, List.nil_append]⟩
  | succ b _ ih =>
    obtain ⟨A,hA⟩ := ih
    refine ⟨additions (rowEligible X (V b) d) (rowGraph X V d b) ++ A, ?_⟩
    rw [rowGraph]
    exact (congrArg (_ ++ ·) hA).trans (List.append_assoc _ _ _).symm

theorem Extends.edges (h : Extends D r u) (d : ℝ) :
    ∃ A, edgeList X D u d = A ++ edgeList X D r d :=
  suffix X d (Nat.succ_le_succ h.1) (fun j hj => h.2 j (Nat.le_of_lt_succ hj))

theorem Extends.approach (h : Extends D r u) (d : ℝ) (b : Bool) :
    encountered X c D r d b ⊆ encountered X c D u d b := by
  intro j hj
  obtain ⟨hj,k,hk,he⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,k,hk.trans h.1,(h.2 k hk) ▸ he⟩

theorem Extends.load_le (h : Extends D r u) (d : ℝ) :
    load X c D r d ≤ load X c D u d := by
  obtain ⟨A,hA⟩ := h.edges X d
  rw [load, load, hA, List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_add_left _ _)
    (card_le_card (h.approach X c d false))) (card_le_card (h.approach X c d true))

theorem Extends.count_le (h : Extends D r u) : count X c n D r ≤ count X c n D u :=
  sum_le_sum fun l _ => h.load_le X c (unit l)

private theorem Extends.unchanged (h : Extends D r u) (d : ℝ)
    (he : load X c D u d ≤ load X c D r d) :
    edgeList X D r d = edgeList X D u d ∧
    ∀ b, encountered X c D r d b = encountered X c D u d b := by
  obtain ⟨A,hA⟩ := h.edges X d
  have hf := card_le_card (h.approach X c d false)
  have ht := card_le_card (h.approach X c d true)
  rw [load, load, hA, List.length_append] at he
  refine ⟨by rw [hA, List.length_eq_zero_iff.mp (show A.length = 0 by omega), List.nil_append],
    fun b => eq_of_subset_of_card_le (h.approach X c d b) ?_⟩
  cases b <;> omega

theorem Extends.strict (h : Extends D r u) {s : Scale} {i : I}
    (ha : ¬ atNode X c s n D r i) (hb : atNode X c s n D u i) :
    count X c n D r < count X c n D u := by
  obtain ⟨l,hl,he⟩ := hb
  refine sum_lt_sum (fun j _ => h.load_le X c (unit j)) ⟨l,hl,?_⟩
  by_contra! hn
  obtain ⟨hg,hf⟩ := h.unchanged X c (unit l) hn
  apply ha
  refine ⟨l,hl,?_⟩
  have hs (b : Bool) : rowStar X c (D.now r).weight (unit l) b (D.now r).time i =
      rowStar X c (D.now u).weight (unit l) b (D.now u).time i := by
    apply sum_congr rfl
    intro j _
    have hj := Finset.ext_iff.mp (hf b) j
    simp only [encountered, mem_filter, mem_univ, true_and] at hj
    simp only [Movement.flag, hj]
    split_ifs <;> rfl
  unfold edgeList at hg
  unfold rowGraphLoad at he ⊢
  rw [hg, hs, hs]
  exact he

theorem Extends.decrease (h : Extends D r u) (hn : 2 ≤ n) (hL : Fintype.card L ≤ 2*n)
    {s : Scale} {i : I} (ha : ¬ atNode X c s n D r i) (hb : atNode X c s n D u i) :
    remaining X c n D u < remaining X c n D r := by
  have h₁ := h.strict X c n ha hb
  have h₂ := (Guard.count_le X c n D u).trans (slots_le L hn hL)
  unfold remaining
  omega

omit [Fintype I] in
theorem Extends.trans {v : State I Q σ} (h : Extends D r u) (g : Extends D u v) :
    Extends D r v :=
  ⟨h.1.trans g.1, fun j hj => (h.2 j hj).trans (g.2 j (hj.trans h.1))⟩

variable {Ω Code A R Y B τ : Type} {S : List Q → Type} [Fintype B]
    (P : Kernels.Problem Ω Code Q A R Y S) (x : I → Ω)
    (p : Plan I Q R Y B σ τ S) (l : List (Letter R B))

omit [Fintype I] in
theorem extension (hl : l.length = p.length)
    (hw : D.past u.data =
      (D.past r.data).extend P x D.blank (D.owner r) (D.reject r) r p l) :
    Extends D r u := by
  have hp : 0 < l.length := by rw [hl, Plan.length]; omega
  simp only [Extends,Source.now,Memory.put,hw,Memory.extend]
  refine ⟨Nat.le_add_right _ _,fun j hj => ?_⟩
  rw [ite_eq_left (show j < (D.past r.data).time + l.length by omega)]
  rcases hj.eq_or_lt with he|he
  · subst j
    simp [Plan.last,Machine.likelihood]
  · simp [he]

omit [Fintype I] in
theorem extend_finish (hl : l.length = p.length)
    (hw : D.past (p.finish P x r l).data =
      (D.past r.data).extend P x D.blank (D.owner r) (D.reject r) r p l) :
    Extends D r (p.finish P x r l) :=
  extension P x p l hl hw

end
end SFM.RestrictionAudit.Guard
