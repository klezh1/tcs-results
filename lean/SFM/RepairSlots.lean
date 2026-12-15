module

public import SFM.RepairPhases

/-!
# Phase records at tied sites and in their enclosing bins

The event list contains one pair (site,score) per distinct signed or
plain score. Each event matters in one exact tie and in at most two
bins. A bin record sees all local normalized signatures, the exact
positions and the full global set that precedes the bin. Passage
through a boundary elsewhere cannot change these data.
-/

@[expose] public section
namespace SFM.Repair.Phases

open Finset
open scoped Classical
noncomputable section

abbrev Event := ℕ × ℝ

inductive Level
  | tie
  | bin

structure Scores (α ι : Type*) where
  K : ℕ
  pos : α → ℕ
  plain : ℕ → ℝ
  signed : ι → α → ℝ

namespace Scores

variable {α ι : Type*} {Q : Type} [DecidableEq Q] (s : Scores α ι)

def bins (l : Level) (t : ℕ) : Finset ℕ :=
  match l with
  | .tie => {t}
  | .bin => {⌊s.plain t * s.K⌋₊, ⌊s.plain t * s.K⌋₊ - 1}

def count : Level → ℕ
  | .tie => 1
  | .bin => 2

theorem bins_card (l : Level) (t : ℕ) : (s.bins l t).card ≤ count l := by
  cases l with
  | tie => simp [bins, count]
  | bin => exact (card_insert_le _ _).trans (by simp [count])

def timestamp (e : Event) := residue s.K e.2

def readSlot (S : Finset Event) (e : Event) :=
  if e ∈ S then ⌊e.2 * s.K⌋₊ - 1 else ⌊e.2 * s.K⌋₊

def place (l : Level) (S : Finset Event) (t : ℕ) : ℕ :=
  match l with
  | .tie => t
  | .bin => s.readSlot S (t, s.plain t)

theorem placed (l : Level) (S : Finset Event) (t : ℕ) :
    s.place l S t ∈ s.bins l t := by
  cases l with
  | tie => simp [place, bins]
  | bin => simp only [place, bins, readSlot]; split <;> simp

theorem neighbors (l : Level) (t : ℕ) {a b : ℕ}
    (ha : a ∈ s.bins l t) (hb : b ∈ s.bins l t) : a ≤ b + 1 := by
  cases l <;> simp only [bins, mem_insert, mem_singleton] at ha hb <;> omega

abbrev Key (ι : Type*) := ℕ × (ι → ℕ)

def localKey (S : Finset Event) (i : α) : Key ι :=
  (s.readSlot S (s.pos i, s.plain (s.pos i)),
    fun j => s.readSlot S (s.pos i, s.signed j i))

def entry (l : Level) (b : ℕ) (S : Finset Event) (i : α) : Entry (Key ι) :=
  let v := s.place l S (s.pos i)
  if b < v then .before
  else if v < b then .after
  else .inside (s.pos i) (s.localKey S i)

/-- Outside the one- or two-element candidate set the entire local
description is independent of the phase, including the side of a cut. -/
theorem entry_outside (l : Level) (b : ℕ) (S T : Finset Event) (i : α)
    (hi : b ∉ s.bins l (s.pos i)) : s.entry l b S i = s.entry l b T i := by
  have hs := s.placed l S (s.pos i)
  have ht := s.placed l T (s.pos i)
  have he : s.place l S (s.pos i) ≠ b := fun h => hi (h ▸ hs)
  have he' : s.place l T (s.pos i) ≠ b := fun h => hi (h ▸ ht)
  have h₁ := s.neighbors l _ hs ht
  have h₂ := s.neighbors l _ ht hs
  simp only [entry]
  split_ifs <;> first | rfl | omega

variable [Fintype α] [Fintype ι]

def sites := univ.image s.pos

def allEvents : Finset Event :=
  s.sites.image (fun t => (t, s.plain t)) ∪
    univ.biUnion (fun j => univ.image fun i => (s.pos i, s.signed j i))

omit [Fintype ι] in
def names (l : Level) := s.sites.biUnion (s.bins l)

def localEvents (l : Level) (b : ℕ) := here s.allEvents (fun e => s.bins l e.1) b

def state (z : ℝ) := passed s.allEvents s.timestamp z

def localState (l : Level) (b : ℕ) (z : ℝ) := passed (s.localEvents l b) s.timestamp z

theorem plain_mem (i : α) : (s.pos i, s.plain (s.pos i)) ∈ s.allEvents :=
  mem_union_left _ (mem_image_of_mem (fun t => (t, s.plain t))
    (mem_image_of_mem s.pos (mem_univ i)))

theorem signed_mem (i : α) (j : ι) : (s.pos i, s.signed j i) ∈ s.allEvents :=
  mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ j,
    mem_image_of_mem (fun i => (s.pos i, s.signed j i)) (mem_univ i)⟩)

theorem read_slot_eq {e : Event} (he : e ∈ s.allEvents) (hk : 0 < s.K) (hy : 1 ≤ e.2)
    {θ : ℝ} (hl : 0 ≤ θ) (hu : θ ≤ 1) :
    s.readSlot (s.state (residue s.K θ)) e = ⌊(e.2-θ)*s.K⌋₊ + ⌊θ*s.K⌋₊ := by
  rw [← normalized _ hu hy, one_drop hk hy (residue_bounds _ hl).1 (residue_bounds _ hl).2]
  have hx : e ∈ s.state (residue s.K θ) ↔ residue s.K e.2 < residue s.K θ :=
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨he, h⟩⟩
  simp only [readSlot, hx]

theorem local_entry (l : Level) (b : ℕ) (z : ℝ) :
    s.entry l b (s.localState l b z) = s.entry l b (s.state z) := by
  funext i
  by_cases hi : b ∈ s.bins l (s.pos i)
  · have he (u : ℝ) :
        s.readSlot (s.localState l b z) (s.pos i, u) =
          s.readSlot (s.state z) (s.pos i, u) := by
      simp only [readSlot, localState, localEvents, state, passed, here, mem_filter, hi,
        and_true]
    have hp : s.place l (s.localState l b z) (s.pos i) = s.place l (s.state z) (s.pos i) := by
      cases l
      · rfl
      · exact he _
    have hkey : s.localKey (s.localState l b z) i = s.localKey (s.state z) i :=
      Prod.ext (he _) (funext fun j => he (s.signed j i))
    simp only [entry, hp, hkey]
  exact s.entry_outside l b _ _ i hi

abbrev Reader (α ι : Type*) (Q : Type) := ℕ → (α → Entry (Key ι)) → Finset Q

def saved (l : Level) (read : Reader α ι Q) :=
  catalogue (s.names l) s.allEvents (fun e => s.bins l e.1) s.timestamp
    (fun b T => read b (s.entry l b T))

def needed (l : Level) (read : Reader α ι Q) (z : ℝ) :=
  (s.names l).biUnion fun b => read b (s.entry l b (s.state z))

theorem lookup (l : Level) (read : Reader α ι Q) (z : ℝ) :
    s.needed l read z ⊆ s.saved l read := by
  intro q hq
  obtain ⟨b, hb, hq⟩ := mem_biUnion.mp hq
  rw [← s.local_entry l b z] at hq
  exact registered s.allEvents (fun e => s.bins l e.1) s.timestamp
    (fun b T => read b (s.entry l b T)) z hb hq

omit [Fintype ι] in
theorem names_card (l : Level) : (s.names l).card ≤ s.sites.card * count l :=
  per_reader (fun t _ => s.bins_card l t)

theorem saved_card (l : Level) (read : Reader α ι Q) {P : ℕ}
    (hread : ∀ b ∈ s.names l, ∀ S ∈ patterns (s.localEvents l b) s.timestamp,
      (read b (s.entry l b S)).card ≤ P) :
    (s.saved l read).card ≤ (s.allEvents.card + s.sites.card) * count l * P := by
  unfold saved
  refine (catalogue_cost (A := count l) (P := P) (s.names l) s.allEvents
    (fun e => s.bins l e.1) s.timestamp (fun b T => read b (s.entry l b T))
    (fun e _ => s.bins_card l e.1) hread).trans ?_
  rw [add_mul s.allEvents.card]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (s.names_card l) _)

end Scores

end
end SFM.Repair.Phases
