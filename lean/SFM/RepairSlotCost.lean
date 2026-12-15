module

public import SFM.RepairSlots

/-!
# Physical bills and correctness of all-phase lookup

Plateau estimates for signed fields apply to the number of events,
even for many atoms at one site. The records are purchased once. The
query tree can then look up the exact sign or ratio data at any phase.
-/

@[expose] public section
namespace SFM.Repair.Phases.Scores

open Finset Kernels
open scoped Classical
noncomputable section

variable {α ι : Type*} {Q : Type} [DecidableEq Q] (s : Scores α ι)
  [Fintype α] [Fintype ι]

omit [Fintype ι] in
theorem pair_card (j : ι) (D : Finset α) (a b : ℕ → ℝ)
    (hp : ∀ i ∉ D, s.signed j i = a (s.pos i) ∨ s.signed j i = b (s.pos i)) :
    (univ.image (fun i => (s.pos i, s.signed j i))).card ≤
      2 * s.sites.card + D.card := by
  let A := s.sites.image fun q => (q,a q)
  let B := s.sites.image fun q => (q,b q)
  let E := D.image fun i => (s.pos i, s.signed j i)
  have hs : univ.image (fun i => (s.pos i, s.signed j i)) ⊆ A ∪ B ∪ E := by
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    by_cases hi : i ∈ D
    · exact mem_union_right _ (mem_image_of_mem (fun i => (s.pos i, s.signed j i)) hi)
    have hm : s.pos i ∈ s.sites := mem_image_of_mem _ (mem_univ i)
    apply mem_union_left
    rcases hp i hi with hu | hv
    · rw [hu]
      exact mem_union_left _ (mem_image_of_mem (fun q => (q,a q)) hm)
    · rw [hv]
      exact mem_union_right _ (mem_image_of_mem (fun q => (q,b q)) hm)
  have ha : A.card ≤ s.sites.card := card_image_le
  have hb : B.card ≤ s.sites.card := card_image_le
  have he : E.card ≤ D.card := card_image_le
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add ha hb)) he))

theorem event_count {T : ℕ} (D : ι → Finset α) (a b : ι → ℕ → ℝ)
    (hp : ∀ j i, i ∉ D j → s.signed j i = a j (s.pos i) ∨ s.signed j i = b j (s.pos i))
    (hd : ∀ j, (D j).card ≤ T) :
    s.allEvents.card ≤ s.sites.card + Fintype.card ι * (2 * s.sites.card + T) := by
  refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
  rw [← card_univ]
  exact per_reader (fun j _ => (s.pair_card j (D j) (a j) (b j) (hp j)).trans
    (Nat.add_le_add_left (hd j) _))

def cache (tie bin : Reader α ι Q) := s.saved .tie tie ∪ s.saved .bin bin

def levelBound (Q T J P : ℕ) : ℕ := 3 * (2 * Q + J * (2 * Q + T)) * P

theorem cache_size {P T : ℕ} (tie bin : Reader α ι Q)
    (ht : ∀ b ∈ s.names .tie, ∀ S ∈ patterns (s.localEvents .tie b) s.timestamp,
      (tie b (s.entry .tie b S)).card ≤ P)
    (hb : ∀ b ∈ s.names .bin, ∀ S ∈ patterns (s.localEvents .bin b) s.timestamp,
      (bin b (s.entry .bin b S)).card ≤ P)
    (he : s.allEvents.card ≤ s.sites.card + Fintype.card ι * (2 * s.sites.card + T)) :
    (s.cache tie bin).card ≤ levelBound s.sites.card T (Fintype.card ι) P := by
  refine (card_union_le _ _).trans ((Nat.add_le_add (s.saved_card .tie tie ht)
    (s.saved_card .bin bin hb)).trans ?_)
  rw [← add_mul, levelBound]
  apply Nat.mul_le_mul_right
  simp only [count]
  omega

theorem phase_paid {tie bin : Reader α ι Q} {h : List Q}
    (hp : s.cache tie bin ⊆ h.toFinset) (z : ℝ) :
    s.needed .tie tie z ⊆ h.toFinset ∧ s.needed .bin bin z ⊆ h.toFinset := by
  have hh := union_subset_iff.mp hp
  exact ⟨(s.lookup .tie tie z).trans hh.1, (s.lookup .bin bin z).trans hh.2⟩

theorem prepare {Ω Code R A Y : Type} {S : List Q → Type}
    (M : Problem Ω Code Q A R Y S) {d H P T : ℕ} (h : List Q)
    (tie bin : Reader α ι Q)
    (ht : ∀ b ∈ s.names .tie, ∀ S ∈ patterns (s.localEvents .tie b) s.timestamp,
      (tie b (s.entry .tie b S)).card ≤ P)
    (hb : ∀ b ∈ s.names .bin, ∀ S ∈ patterns (s.localEvents .bin b) s.timestamp,
      (bin b (s.entry .bin b S)).card ≤ P)
    (he : s.allEvents.card ≤ s.sites.card + Fintype.card ι * (2 * s.sites.card + T))
    (k : R → Policy Q R Y S (extend h (s.cache tie bin)) d H) :
    ∃ q ≤ levelBound s.sites.card T (Fintype.card ι) P,
      ∃ p : R → Policy Q R Y S h (d + q) H,
        (∀ z, s.needed .tie tie z ⊆ (extend h (s.cache tie bin)).toFinset ∧
          s.needed .bin bin z ⊆ (extend h (s.cache tie bin)).toFinset) ∧
        ∀ w, chance M M.prob w (p (lastReply M w h)) =
          chance M M.prob w (k (lastReply M w (extend h (s.cache tie bin)))) := by
  obtain ⟨p, hp⟩ := batch M h (s.cache tie bin) k
  exact ⟨_, (fresh_card _ _).trans (s.cache_size tie bin ht hb he), p,
    s.phase_paid (extend_contains _ _), hp⟩

end
end SFM.Repair.Phases.Scores
