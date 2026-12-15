module

public import SFM.RepairBatch

/-!
# Maintaining all threshold queries in the original table

A threshold pins in every birth label at the top and excludes every
birth label at zero. The initiation bill counts distinct occupied
positions. Later changes pay only for thresholds crossed by traces.
-/

@[expose] public section
namespace SFM.Repair

open Finset Kernels
open scoped Classical
noncomputable section

variable {α : Type*} {K : Type*} [Fintype α]

def above (x : Layout α K) (t : ℕ) : Finset α :=
  univ.filter fun i => t ≤ x.pos i

theorem mem_above {x : Layout α K} {t : ℕ} {i : α} :
    i ∈ above x t ↔ t ≤ x.pos i := by simp [above]

theorem above_eq {x y : Layout α K} {Z : Finset α} {t : ℕ}
    (h : FixedOff x y Z) (ht : t ∉ trace x y Z) : above x t = above y t := by
  ext i
  rw [mem_above, mem_above]
  by_cases hi : i ∈ Z
  · exact not_mem_segment (fun hm => ht (mem_biUnion.mpr ⟨i, hi, hm⟩))
  rw [(h i hi).1]

theorem above_eq_occupied (x : Layout α K) {t : ℕ}
    (hn : (above x t).Nonempty) :
    ∃ u ∈ univ.image x.pos, above x t = above x u := by
  let A := (above x t).image x.pos
  have ha : A.Nonempty := hn.image _
  let u := A.min' ha
  obtain ⟨i, hi, ei⟩ := mem_image.mp (A.min'_mem ha)
  change x.pos i = u at ei
  refine ⟨u, ei ▸ mem_image_of_mem _ (mem_univ i), ?_⟩
  ext j
  rw [mem_above, mem_above]
  constructor
  · exact fun hj => A.min'_le _ (mem_image_of_mem _ (mem_above.mpr hj))
  · exact fun hj => (mem_above.mp hi).trans (ei.symm ▸ hj)

variable {β : Type} [DecidableEq β] (pre : Finset β) (atoms : α → Finset β)

def cut (x : Layout α K) (t : ℕ) : Finset β := expand pre atoms (above x t)

/-- The first positive mesh threshold is one. The last includes only
labels pinned at the top, assuming all positions are at most top. -/
def cuts (top : ℕ) (x : Layout α K) : Finset (Finset β) :=
  (Icc 1 top).image (cut pre atoms x)

theorem cuts_card (top : ℕ) (x : Layout α K) :
    (cuts pre atoms top x).card ≤ (univ.image x.pos).card + 1 := by
  let U := (univ.image x.pos).image (cut pre atoms x)
  have hc : cuts pre atoms top x ⊆ insert pre U := by
    intro q hq
    obtain ⟨t, _, rfl⟩ := mem_image.mp hq
    rcases (above x t).eq_empty_or_nonempty with h | h
    · simp [cut, expand, h]
    obtain ⟨u, hu, he⟩ := above_eq_occupied x h
    exact mem_insert_of_mem (mem_image.mpr ⟨u, hu, by simp only [cut, he]⟩)
  exact (card_le_card hc).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
    (show U.card ≤ (univ.image x.pos).card from card_image_le) _))

theorem cuts_init (top : ℕ) (x : Layout α K) (h : List (Finset β)) :
    (fresh h (cuts pre atoms top x)).length ≤ (univ.image x.pos).card + 1 := by
  rw [fresh_length]
  exact (card_le_card sdiff_subset).trans (cuts_card pre atoms top x)

/-- Even if an old threshold was unoccupied, its address was one of the
old cuts. Every *new* address can be charged to a traced lattice site. -/
theorem cuts_subset (top : ℕ) {x y : Layout α K} {Z : Finset α} (h : FixedOff x y Z) :
    cuts pre atoms top y \ cuts pre atoms top x ⊆
      (trace x y Z).image (cut pre atoms y) := by
  intro q hq
  obtain ⟨hq', hn⟩ := mem_sdiff.mp hq
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hq'
  by_cases hm : t ∈ trace x y Z
  · exact mem_image_of_mem _ hm
  exact False.elim (hn (mem_image.mpr ⟨t, ht, by simp only [cut, above_eq h hm]⟩))

theorem cuts_repair (top : ℕ) {x y : Layout α K} {Z : Finset α} (h : FixedOff x y Z)
    {history : List (Finset β)} (hpaid : cuts pre atoms top x ⊆ history.toFinset) :
    (fresh history (cuts pre atoms top y)).length ≤
      ∑ i ∈ Z, (displacement (x.pos i) (y.pos i) + 1) :=
  (fresh_bound hpaid).trans ((card_le_card (cuts_subset pre atoms top h)).trans
    (card_image_le.trans (trace_card _ _ _)))

/-- The construction also provides the physical policy carrying out
these acquisitions before resuming a reply-dependent continuation. -/
theorem cuts_policy {Ω Code R A Y : Type} {S : List (Finset β) → Type}
    (P : Problem Ω Code (Finset β) A R Y S) {d H top D : ℕ}
    {x y : Layout α K} {Z : Finset α} (h : FixedOff x y Z)
    (hd : ∀ i ∈ Z, displacement (x.pos i) (y.pos i) ≤ D) (history : List (Finset β))
    (hpaid : cuts pre atoms top x ⊆ history.toFinset)
    (k : R → Policy (Finset β) R Y S (extend history (cuts pre atoms top y)) d H) :
    ∃ q ≤ Z.card * (D + 1), ∃ p : R → Policy (Finset β) R Y S history (d + q) H,
      (∀ t ∈ Icc 1 top, cut pre atoms y t ∈ extend history (cuts pre atoms top y)) ∧
      ∀ w : Ω, chance P P.prob w (p (lastReply P w history)) =
        chance P P.prob w (k (lastReply P w (extend history (cuts pre atoms top y)))) := by
  obtain ⟨p, hp⟩ := batch P history (cuts pre atoms top y) k
  refine ⟨_, (fresh_bound hpaid).trans ((card_le_card (cuts_subset pre atoms top h)).trans
    (card_image_le.trans (trace_card_le hd))), p, ?_, hp⟩
  exact fun t ht => mem_extend.mpr (Or.inl (mem_image_of_mem _ ht))

end
end SFM.Repair
