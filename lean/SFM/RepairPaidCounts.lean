module

public import SFM.RepairCountReads
public import SFM.PriceTransportLayers

/-!
# Actual count-prefix addresses in the all-phase catalogue

The global phase is used for the true upper masks. Translating slot
indices by a common amount does not change a signature, the order of
counts or the set of count upper masks. Only the lookup uses a residue.
All locations and thresholds in the public conclusion use unshifted
keys and the mask count of the transport implementation.
-/

@[expose] public section
namespace SFM.Repair.Phases.Scores

open Finset PriceTransport
open scoped Classical
noncomputable section

variable {α Z : Type*} [Fintype α] [Fintype Z] {Q : Type} [DecidableEq Q]
  {s : Scores α (Signs Z)} {θ : ℝ}

def masks (s : Scores α (Signs Z)) (θ : ℝ) (j : Signs Z × Fin (2*s.K)) :=
  Mesh.masks (s.signed j.1) s.K θ j.2

def raw (s : Scores α (Signs Z)) (l : Level) (θ : ℝ) (i : α) : ℕ :=
  match l with
  | .tie => s.pos i
  | .bin => Mesh.key (s.plain (s.pos i)) θ s.K

def shift (s : Scores α (Signs Z)) (l : Level) (θ : ℝ) : ℕ :=
  match l with
  | .tie => 0
  | .bin => ⌊θ*s.K⌋₊

theorem location_eq (h : s.Balanced) (hl : 0 ≤ θ) (hu : θ ≤ 1) (l : Level) (i : α) :
    s.location l (residue s.K θ) i = s.raw l θ i + s.shift l θ := by
  cases l
  · rfl
  · exact s.read_slot_eq (s.plain_mem i) h.positive (h.plain i) hl hu

theorem signature_eq (h : s.Balanced) (hl : 0 ≤ θ) (hu : θ ≤ 1) (i : α) (j : Signs Z) :
    (s.localKey (s.state (residue s.K θ)) i).2 j =
      Mesh.key (s.signed j i) θ s.K + ⌊θ*s.K⌋₊ :=
  s.read_slot_eq (s.signed_mem i j) h.positive (h.bounds j i).1 hl hu

theorem same_signature (h : s.Balanced) (hl : 0 ≤ θ) (hu : θ ≤ 1) (i j : α) :
    (s.localKey (s.state (residue s.K θ)) i).2 =
      (s.localKey (s.state (residue s.K θ)) j).2 ↔
      ∀ a, i ∈ s.masks θ a ↔ j ∈ s.masks θ a := by
  rw [funext_iff]
  simp only [signature_eq h hl hu, Nat.add_right_cancel_iff]
  constructor
  · intro he a
    exact (Mesh.mask_iff _ _ hl (h.bounds a.1 i).2 (h.bounds a.1 j).2).mpr (he a.1) a.2
  · intro hm a
    exact (Mesh.mask_iff _ _ hl (h.bounds a i).2 (h.bounds a j).2).mp (fun k => hm (a,k))

variable [DecidableEq α]

theorem raw_count (h : s.Balanced) (hl : 0 ≤ θ) (i : α) :
    CountSort.count (s.masks θ) i = ∑ j, Mesh.key (s.signed j i) θ s.K := by
  rw [CountSort.count, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [← Mesh.count_masks (s.signed j) s.K hl i (h.bounds j i).2, CountSort.count, card_filter]
  rfl

theorem total_eq (h : s.Balanced) (hl : 0 ≤ θ) (hu : θ ≤ 1) (i : α) :
    total (s.localKey (s.state (residue s.K θ)) i) =
      CountSort.count (s.masks θ) i + Fintype.card (Signs Z) * ⌊θ*s.K⌋₊ := by
  simp only [total, signature_eq h hl hu, sum_add_distrib, sum_const, smul_eq_mul,
    card_univ, raw_count h hl]

def physical (s : Scores α (Signs Z)) (l : Level) (θ : ℝ) (b c : ℕ) :=
  (univ.filter fun i => b < s.raw l θ i) ∪
    ((univ.filter fun i => s.raw l θ i = b) ∩ CountSort.top (CountSort.count (s.masks θ)) c)

theorem physical_eq (h : s.Balanced) (hl : 0 ≤ θ) (hu : θ ≤ 1) (l : Level) (b c : ℕ) :
    s.physical l θ b c = countPrefix
      (s.entry l (b + s.shift l θ) (s.state (residue s.K θ)))
      (c + Fintype.card (Signs Z) * ⌊θ*s.K⌋₊) := by
  ext i
  have he : s.place l (s.state (residue s.K θ)) (s.pos i) =
      s.raw l θ i + s.shift l θ := location_eq h hl hu l i
  simp only [physical, mem_union, mem_filter, mem_univ, true_and, mem_inter, CountSort.mem_top,
    countPrefix, before_entry, inside_entry, he, Nat.add_right_cancel_iff,
    Nat.add_lt_add_iff_right]
  by_cases hi : s.raw l θ i = b
  · rw [s.value_entry _ _ _ _ (by rw [he, hi]), total_eq h hl hu]
    simp
  simp [hi]

theorem physical_mem (h : s.Balanced) (hl : 0 ≤ θ) (hu : θ ≤ 1) (l : Level)
    (proj : Finset α → Q) (i : α) (c : ℕ) :
    proj (s.physical l θ (s.raw l θ i) c) ∈ s.atPhase l (countRead proj) (residue s.K θ) := by
  rw [physical_eq h hl hu]
  apply mem_biUnion.mpr
  exact ⟨_, mem_image.mpr ⟨i, mem_univ _, location_eq h hl hu _ _⟩, countRead_mem _ _ _ _⟩

theorem physical_paid (h : s.Balanced) (hl : 0 ≤ θ) (hu : θ ≤ 1) (l : Level)
    (proj : Finset α → Q) (i : α) (c : ℕ) {history : List Q}
    (hp : s.saved l (countRead proj) ⊆ history.toFinset) :
    proj (s.physical l θ (s.raw l θ i) c) ∈ history :=
  List.mem_toFinset.mp (hp ((s.available l _ _) (physical_mem h hl hu l proj i c)))

end
end SFM.Repair.Phases.Scores
