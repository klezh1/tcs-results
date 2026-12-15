module

public import SFM.RepairSlotCost

/-!
# Comparing each new phase directly to the stored installation

The geometric trace includes unchanged positions at which a key is
modified. The phase may be chosen after all the center changes. Only
occupied ties and bins need any record, so a name absent from the old
installation causes no exception to the trace bound.
-/

@[expose] public section
namespace SFM.Repair.Phases.Scores

open Finset
open scoped Classical
noncomputable section

variable {α ι : Type*} [Fintype α] [Fintype ι] {Q : Type} [DecidableEq Q]
  {s t : Scores α ι} {Z : Finset α}

def location (s : Scores α ι) (l : Level) (z : ℝ) (i : α) :=
  s.place l (s.state z) (s.pos i)

def occupied (s : Scores α ι) (l : Level) (z : ℝ) := univ.image (s.location l z)

def atPhase (s : Scores α ι) (l : Level) (read : Reader α ι Q) (z : ℝ) :=
  (s.occupied l z).biUnion fun b => read b (s.entry l b (s.state z))

theorem available (s : Scores α ι) (l : Level) (read : Reader α ι Q) (z : ℝ) :
    s.atPhase l read z ⊆ s.saved l read := by
  apply Subset.trans _ (s.lookup l read z)
  intro q hq
  obtain ⟨b, hb, h⟩ := mem_biUnion.mp hq
  obtain ⟨i, _, rfl⟩ := mem_image.mp hb
  refine mem_biUnion.mpr ⟨_, ?_, h⟩
  exact mem_biUnion.mpr ⟨s.pos i, mem_image_of_mem _ (mem_univ i), s.placed _ _ _⟩

structure Stable (s t : Scores α ι) (Z : Finset α) : Prop where
  K : s.K = t.K
  plain : s.plain = t.plain
  pos : ∀ i ∉ Z, s.pos i = t.pos i
  signed : ∀ i ∉ Z, ∀ j, s.signed j i = t.signed j i

theorem Stable.read (h : Stable s t Z) (z : ℝ) {e : Event}
    (hs : e ∈ s.allEvents) (ht : e ∈ t.allEvents) :
    s.readSlot (s.state z) e = t.readSlot (t.state z) e := by
  have he : e ∈ s.state z ↔ e ∈ t.state z := by
    have hh : s.timestamp e = t.timestamp e := by rw [timestamp, timestamp, h.K]
    exact ⟨fun hm => mem_filter.mpr ⟨ht, hh ▸ (mem_filter.mp hm).2⟩,
      fun hm => mem_filter.mpr ⟨hs, hh.symm ▸ (mem_filter.mp hm).2⟩⟩
  simp only [readSlot, he, h.K]

theorem Stable.key (h : Stable s t Z) (z : ℝ) {i : α} (hi : i ∉ Z) :
    s.localKey (s.state z) i = t.localKey (t.state z) i := by
  apply Prod.ext
  · have he := h.read z (s.plain_mem i)
      (show (s.pos i, s.plain (s.pos i)) ∈ t.allEvents by
        rw [h.pos i hi, h.plain]
        exact t.plain_mem i)
    rw [h.pos i hi, h.plain] at he
    simp only [localKey, h.pos i hi, h.plain, he]
  · funext j
    have he := h.read z (s.signed_mem i j)
      (show (s.pos i, s.signed j i) ∈ t.allEvents by
        rw [h.pos i hi, h.signed i hi]
        exact t.signed_mem i j)
    rw [h.pos i hi, h.signed i hi] at he
    simp only [localKey, h.pos i hi, h.signed i hi, he]

theorem Stable.loc (h : Stable s t Z) (l : Level) (z : ℝ) {i : α} (hi : i ∉ Z) :
    s.location l z i = t.location l z i := by
  cases l
  · exact h.pos i hi
  · exact congrArg Prod.fst (h.key z hi)

def touched (s t : Scores α ι) (Z : Finset α) (l : Level) (z : ℝ) :=
  Z.biUnion (fun i => segment (s.location l z i) (t.location l z i))

theorem retained (h : Stable s t Z) (l : Level) (z : ℝ) {b : ℕ}
    (hb : b ∉ s.touched t Z l z) :
    s.entry l b (s.state z) = t.entry l b (t.state z) := by
  funext i
  have he {v : Scores α ι} : v.entry l b (v.state z) i =
      if b < v.location l z i then .before
      else if v.location l z i < b then .after
      else .inside (v.pos i) (v.localKey (v.state z) i) := rfl
  rw [he, he]
  by_cases hi : i ∈ Z
  · have hn : b ∉ segment (s.location l z i) (t.location l z i) :=
      fun hm => hb (mem_biUnion.mpr ⟨i, hi, hm⟩)
    rw [mem_segment] at hn
    split_ifs <;> first | rfl | omega
  rw [h.loc l z hi, h.key z hi, h.pos i hi]

theorem old_name (h : Stable s t Z) (l : Level) (z : ℝ) {b : ℕ}
    (hb : b ∉ s.touched t Z l z) (hn : b ∈ t.occupied l z) :
    b ∈ s.occupied l z := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
  have hn' : i ∉ Z := by
    intro hz
    exact hb (mem_biUnion.mpr ⟨i, hz, mem_segment.mpr ⟨min_le_right _ _, le_max_right _ _⟩⟩)
  exact mem_image.mpr ⟨i, hi, h.loc l z hn'⟩

theorem repair (h : Stable s t Z) (l : Level) (read : Reader α ι Q) (z : ℝ)
    {D P : ℕ}
    (hd : ∀ i ∈ Z, displacement (s.location l z i) (t.location l z i) ≤ D)
    (hc : ∀ b ∈ t.occupied l z, (read b (t.entry l b (t.state z))).card ≤ P)
    {history : List Q} (hp : s.saved l read ⊆ history.toFinset) :
    (fresh history (t.atPhase l read z)).length ≤ Z.card * (D + 1) * P := by
  let U := t.occupied l z ∩ s.touched t Z l z
  have hs : t.atPhase l read z \ s.saved l read ⊆
      U.biUnion (fun b => read b (t.entry l b (t.state z))) := by
    intro q hq
    obtain ⟨hq, hn⟩ := mem_sdiff.mp hq
    obtain ⟨b, hb, he⟩ := mem_biUnion.mp hq
    by_cases hm : b ∈ s.touched t Z l z
    · exact mem_biUnion.mpr ⟨b, mem_inter.mpr ⟨hb, hm⟩, he⟩
    rw [← retained h l z hm] at he
    exact False.elim (hn ((s.available l read z)
      (mem_biUnion.mpr ⟨b, old_name h l z hm hb, he⟩)))
  have hu : U.card ≤ Z.card * (D + 1) := by
    refine (card_le_card inter_subset_right).trans ?_
    exact per_reader fun i hi => (segment_card _ _).le.trans
      (Nat.add_le_add_right (hd i hi) 1)
  exact (fresh_bound hp).trans ((card_le_card hs).trans
    ((per_reader fun b hb => hc b (mem_inter.mp hb).1).trans (Nat.mul_le_mul_right _ hu)))

end
end SFM.Repair.Phases.Scores
