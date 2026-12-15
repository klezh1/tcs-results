module
public import SFM.EpochCountsMatches

/-!
# Successive greedy matchings on public records

At a visit choose a largest extension from the offered pairs, breaking
ties using only old edges with a birth in the batch. This is a deterministic
maximal extension. Old edges persist and every offered edge meets a
chosen one in its own birth epoch. Information needed to price a new
edge is public at that visit.
-/

@[expose] public section
namespace SFM.EpochCounts.Selection
open Finset Movement Resample Information Ticks Ticks.History
open scoped Classical
noncomputable section

variable {L : Type*}

/-- Endpoint conflicts are local to a birth. -/
def Compatible (S : Finset (MatchedPair L)) :=
  ∀ p ∈ S, ∀ q ∈ S, p.birth = q.birth → ∀ i, p.endpoint i → q.endpoint i → p = q

theorem insert_ok {S : Finset (MatchedPair L)} (hs : Compatible S) {p : MatchedPair L}
    (h : ¬ ∃ q ∈ S, p.birth = q.birth ∧ ∃ i, p.endpoint i ∧ q.endpoint i) :
    Compatible (insert p S) := by
  intro x hx y hy he i hi hj
  rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
  · rfl
  · exact (h ⟨_,hy',he,i,hi,hj⟩).elim
  · exact (h ⟨_,hx',he.symm,i,hj,hi⟩).elim
  · exact hs _ hx' _ hy' he _ hi hj

theorem exists_extension (S B : Finset (MatchedPair L)) :
    ∃ Q : Finset (MatchedPair L), S ⊆ Q ∧ Q ⊆ S ∪ B ∧
      (Compatible S → Compatible Q) ∧
      (Compatible S → ∀ p ∈ B, ∃ q ∈ Q, p.birth = q.birth ∧
        ∃ i, p.endpoint i ∧ q.endpoint i) := by
  by_cases hS : Compatible S
  · let C := (S ∪ B).powerset.filter fun Q => S ⊆ Q ∧ Compatible Q
    have h : S ∈ C := mem_filter.mpr
      ⟨mem_powerset.mpr subset_union_left, Subset.rfl, hS⟩
    obtain ⟨Q,hQ,hmax⟩ := exists_max_image C card ⟨_,h⟩
    obtain ⟨hu,hs,hc⟩ := mem_filter.mp hQ
    refine ⟨Q,hs,mem_powerset.mp hu,fun _ => hc,?_⟩
    intro _ p hp
    by_contra hn
    have hno : p ∉ Q := fun h => hn ⟨p,h,rfl,p.left,Or.inl rfl,Or.inl rfl⟩
    have hh : insert p Q ∈ C := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset (mem_union_right _ hp) (mem_powerset.mp hu)),
        hs.trans (subset_insert _ _), insert_ok hc hn⟩
    have hm := hmax _ hh
    rw [card_insert_of_notMem hno] at hm
    omega
  · exact ⟨S,Subset.rfl,subset_union_left,id,fun h => (hS h).elim⟩

structure Extension (S B : Finset (MatchedPair L)) where
  choose : Finset (MatchedPair L)
  choose_spec : S ⊆ choose ∧ choose ⊆ S ∪ B ∧
    (Compatible S → Compatible choose) ∧
    (Compatible S → ∀ p ∈ B, ∃ q ∈ choose, p.birth = q.birth ∧
      ∃ i, p.endpoint i ∧ q.endpoint i)

def relevant (S B : Finset (MatchedPair L)) :=
  S.filter fun p => ∃ q ∈ B, p.birth = q.birth

/-- Old records of earlier epochs cannot influence the tie break. -/
def possible (S B : Finset (MatchedPair L)) : Extension S B where
  choose := S ∪ (exists_extension (relevant S B) B).choose
  choose_spec := by
    let C := relevant S B
    let Q := (exists_extension C B).choose
    obtain ⟨hc,hq,hg,hh⟩ := (exists_extension C B).choose_spec
    have hcs : C ⊆ S := filter_subset _ _
    have hc' (h : Compatible S) : Compatible C :=
      fun p hp q hq => h p (hcs hp) q (hcs hq)
    have mixed (h : Compatible S) {p q : MatchedPair L} (hp : p ∈ S) (ht : q ∈ Q)
        (he : p.birth = q.birth) (i : L) (hi : p.endpoint i) (hj : q.endpoint i) :
        p = q := by
      rcases mem_union.mp (hq ht) with hx | hx
      · exact h p hp q (hcs hx) he i hi hj
      · have hr : p ∈ C := mem_filter.mpr ⟨hp,q,hx,he⟩
        exact hg (hc' h) p (hc hr) q ht he i hi hj
    refine ⟨subset_union_left,union_subset subset_union_left
      (hq.trans (union_subset_union hcs Subset.rfl)),?_,?_⟩
    · intro h p hp q ht he i hi hj
      rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp ht with ht|ht
      · exact h p hp q ht he i hi hj
      · exact mixed h hp ht he i hi hj
      · exact (mixed h ht hp he.symm i hj hi).symm
      · exact hg (hc' h) p hp q ht he i hi hj
    · intro h p hp
      obtain ⟨q,ht,he,hi⟩ := hh (hc' h) p hp
      exact ⟨q,mem_union_right _ ht,he,hi⟩

def extend (S B : Finset (MatchedPair L)) := (possible S B).choose

def part (b : ℕ) (S : Finset (MatchedPair L)) := S.filter fun p => p.birth = b

theorem part_extend (S B : Finset (MatchedPair L)) (b : ℕ)
    (h : ∀ p ∈ B, p.birth = b) : part b (extend S B) = extend (part b S) B := by
  have he : relevant (part b S) B = relevant S B := by
    ext p
    simp only [relevant,part,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun ⟨hp,q,hq,hp'⟩ =>
      ⟨⟨hp,hp'.trans (h q hq)⟩,q,hq,hp'⟩⟩
  let Q := (exists_extension (relevant S B) B).choose
  have hh : part b Q = Q := by
    apply filter_true_of_mem
    intro p hp
    rcases mem_union.mp ((exists_extension (relevant S B) B).choose_spec.2.1 hp) with hs|hb
    · obtain ⟨q,hq,hp'⟩ := (mem_filter.mp hs).2
      exact hp'.trans (h q hq)
    · exact h p hb
  change part b (S ∪ Q) = part b S ∪ (exists_extension (relevant (part b S) B) B).choose
  rw [he]
  exact (filter_union _ _ _).trans (congrArg (part b S ∪ ·) hh)

variable {Ω T : Type*} [Fintype Ω] {H : History Ω T}

structure Offers (H : History Ω T) (L : Type*) where
  batch : ℕ → Ω → Finset (MatchedPair L)
  time : ∀ t a, ∀ p ∈ batch t a, p.chosen = t
  known : ∀ t a b, H.info t a = H.info t b → batch t a = batch t b

namespace Offers
variable (O : Offers H L)

/-- State after all visits strictly before t. -/
def state (a : Ω) : ℕ → Finset (MatchedPair L)
  | 0 => ∅
  | t+1 => extend (state a t) (O.batch t a)

theorem grows (a : Ω) : Monotone (O.state a) :=
  monotone_nat_of_le_succ fun t => (possible (O.state a t) (O.batch t a)).choose_spec.1

theorem compatible (a : Ω) (t : ℕ) : Compatible (O.state a t) := by
  induction t with
  | zero => simp [Compatible,state]
  | succ t ih => exact (possible _ _).choose_spec.2.2.1 ih

theorem covers {a : Ω} {t : ℕ} {p : MatchedPair L} (hp : p ∈ O.batch t a) :
    ∃ q ∈ O.state a (t+1), p.birth = q.birth ∧ ∃ i, p.endpoint i ∧ q.endpoint i :=
  (possible _ _).choose_spec.2.2.2 (O.compatible a t) _ hp

theorem offered {a : Ω} {t : ℕ} {p : MatchedPair L} (hp : p ∈ O.state a t) :
    p.chosen < t ∧ p ∈ O.batch p.chosen a ∧ p ∈ O.state a (p.chosen+1) := by
  induction t with
  | zero => simp [state] at hp
  | succ t ih =>
    have h : p ∈ O.state a t ∪ O.batch t a :=
      (possible (O.state a t) (O.batch t a)).choose_spec.2.1 hp
    rcases mem_union.mp h with h|h
    · exact ⟨Nat.lt_succ_of_lt (ih h).1, (ih h).2⟩
    · rw [O.time t a p h]
      exact ⟨Nat.lt_succ_self _,h,hp⟩

theorem from_past {a b : Ω} {t : ℕ} (he : H.info t a = H.info t b) :
    O.state a (t+1) = O.state b (t+1) := by
  induction t with
  | zero => simp only [state, O.known _ _ _ he]
  | succ t ih =>
    change extend (O.state a (t+1)) (O.batch (t+1) a) =
      extend (O.state b (t+1)) (O.batch (t+1) b)
    rw [O.known _ _ _ he, ih (H.refines _ _ _ he)]

def final (N : ℕ) (a : Ω) := O.state a (N+1)

/-- In particular the status of a selected edge by t cannot depend
on what happens between t and the horizon. -/
theorem public_record (N : ℕ) {a b : Ω} {t : ℕ} (he : H.info t a = H.info t b)
    (p : MatchedPair L) (ht : p.chosen ≤ t) (hp : p ∈ O.final N a) :
    p ∈ O.final N b := by
  obtain ⟨hn,_,hh⟩ := O.offered hp
  rw [O.from_past (H.earlier ht he)] at hh
  exact O.grows b (Nat.succ_le_succ (Nat.le_of_lt_succ hn)) hh

theorem hit {a : Ω} {t N : ℕ} (ht : t ≤ N) {p : MatchedPair L}
    (hp : p ∈ O.batch t a) :
    ∃ q ∈ O.final N a, q.chosen ≤ t ∧ p.birth = q.birth ∧ ∃ i, p.endpoint i ∧ q.endpoint i := by
  obtain ⟨q,hq,hh⟩ := O.covers hp
  exact ⟨q,O.grows a (Nat.succ_le_succ ht) hq,Nat.le_of_lt_succ (O.offered hq).1,hh⟩

end Offers
end
end SFM.EpochCounts.Selection
