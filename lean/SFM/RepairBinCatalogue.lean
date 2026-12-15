module

public import SFM.RepairFringe

/-!
# Counting the stored and freshly calibrated bins

A record is named by its normalized bin and complete interior snapshot.
Store one per reachable name over all phases, including coincidences.
At a later visit pay for every marked segment and the two endpoint
bins. Every remaining name is present in the original catalogue, with
the same current class assignment throughout its interior.
-/

@[expose] public section
namespace SFM.Repair.Bins

open Finset Phases Phases.Scores
open scoped Classical
noncomputable section

variable {α Z : Type} [Fintype α] [Fintype Z] {s t : Scores α (Signs Z)}
    {T D C b : ℕ} {θ : ℝ} {U : Finset α} {g g' : α → α}

abbrev Name (α Z : Type) := ℕ × Snapshot α Z

def read (α Z : Type) : Reader α (Signs Z) (Name α Z) := fun b v => {(b,v)}

def catalogue (s : Scores α (Signs Z)) := s.saved .bin (read α Z)

def name (s : Scores α (Signs Z)) (θ : ℝ) (b : ℕ) : Name α Z :=
  (b,s.entry .bin b (s.state (residue s.K θ)))

def namesAt (s : Scores α (Signs Z)) (θ : ℝ) :=
  s.occupied .bin (residue s.K θ)

theorem listed (s : Scores α (Signs Z)) (θ : ℝ) {b : ℕ} (hb : b ∈ namesAt s θ) :
    name s θ b ∈ catalogue s :=
  s.available .bin (read α Z) _ (mem_biUnion.mpr ⟨b, hb, mem_singleton_self _⟩)

theorem initial (s : Scores α (Signs Z))
    (he : s.allEvents.card ≤ s.sites.card + Fintype.card (Signs Z) * (2 * s.sites.card + T)) :
    (catalogue s).card ≤
      2 * (2 * s.sites.card + Fintype.card (Signs Z) * (2*s.sites.card + T)) := by
  refine (s.saved_card .bin (read α Z) (P := 1)
    (fun _ _ _ _ => (card_singleton _).le)).trans ?_
  simp only [count]
  omega

def edge (s : Scores α (Signs Z)) (θ : ℝ) (i : ℕ) :=
  s.rawAt .bin θ i + s.shift .bin θ

def dirty (s t : Scores α (Signs Z)) (U : Finset α) (T : ℕ) (θ : ℝ) :=
  s.touched t U .bin (residue s.K θ) ∪ {edge t θ 0, edge t θ T}

theorem changed (h : Stable s t U) (hK : 0 < s.K)
    (hp : ∀ i, 1 ≤ s.plain i) (hl : 0 ≤ θ) (hu : θ ≤ 1)
    (hc : ∀ a b, |s.plain a - s.plain b| * s.K ≤ (C : ℝ) * displacement a b)
    (hd : ∀ i ∈ U, displacement (s.pos i) (t.pos i) ≤ D) (T : ℕ) :
    (dirty s t U T θ).card ≤ U.card * (C*D+1) + 2 := by
  refine (card_union_le _ _).trans (Nat.add_le_add (per_reader ?_) ?_)
  · intro i hi
    rw [segment_card]
    refine Nat.add_le_add_right (bin_distance h hK hp hl hu i ?_) 1
    refine (hc _ _).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hd i hi)) (Nat.cast_nonneg _)
  · exact (card_insert_le _ _).trans_eq (by rw [card_singleton])

theorem retained_name (h : Stable s t U) (hg : ∀ i ∉ U, g i = g' i)
    (hb : b ∈ namesAt t θ) (hn : b ∉ dirty s t U T θ) :
    name t θ b ∈ catalogue s ∧ name s θ b = name t θ b ∧
      (∀ a, inside ((name s θ b).2 a) → g a = g' a) ∧
      b ≠ edge t θ 0 ∧ b ≠ edge t θ T := by
  simp only [dirty,mem_union,mem_insert,mem_singleton,not_or] at hn
  have he : name s θ b = name t θ b := by
    unfold name
    rw [← h.K, retained h .bin _ hn.1]
  have ho : b ∈ namesAt s θ := by
    unfold namesAt at hb ⊢
    rw [← h.K] at hb
    exact old_name h .bin _ hn.1 hb
  refine ⟨he ▸ listed s θ ho, he, ?_,hn.2⟩
  intro a ha
  apply hg
  intro hu
  have hj : s.location .bin (residue s.K θ) a = b :=
    (s.inside_entry _ _ _ _).mp ha
  exact hn.1 (mem_biUnion.mpr ⟨a, hu, hj ▸ mem_segment.mpr
    ⟨min_le_left _ _,le_max_left _ _⟩⟩)

end
end SFM.Repair.Bins
