module

public import SFM.RepairTree

/-!
# Adding a sparse field to a common merge tree

The common record needs only strict key comparisons, key equivalence
and tile equivalence for the occupants of each node. On a clean node
the new primary key is constant, all counts acquire the same offset,
and the new signature is constant. This leaves the three relations
unchanged. A global charge uses the support and the extra cuts of the
plain grid. In particular, a large exterior tie costs nothing to revisit.
-/

@[expose] public section
namespace SFM.Repair

open Finset
open scoped Classical
noncomputable section

variable {α S E : Type*}

/-- A record for stable merging. The three relations respectively
detect strict inversions, runs and signature tiles. They are all false
if either endpoint is outside the indicated part of the tree. -/
abbrev Relations (α : Type*) := α → α → (Prop × Prop × Prop)

def relations (p : α → ℕ) (W : Band) (Y C : α → ℕ) (tag : α → S) (u : Node) :
    Relations α := fun i j =>
  let inside a := p a ∈ W.sites ∧ p a ∈ (nodeBand u).sites
  let same := Y i = Y j ∧ C i = C j
  (inside i ∧ inside j ∧ (Y i < Y j ∨ Y i = Y j ∧ C i < C j),
   inside i ∧ inside j ∧ same, inside i ∧ inside j ∧ same ∧ tag i = tag j)

def common (p : α → ℕ) (W : Band) (C : α → ℕ) (tag : α → S) : Node → Relations α :=
  relations p W (fun _ => 0) C tag

def augmented (p : α → ℕ) (W : Band) (C : α → ℕ) (tag : α → S)
    (Y add : α → ℕ) (extra : α → E) : Node → Relations α :=
  relations p W Y (C + add) fun i => (tag i, extra i)

/-- Which public cuts have been crossed at lattice position t. -/
def slots (cuts : Finset ℕ) (t : ℕ) := cuts.filter fun q => q ≤ t

theorem slots_eq {B : Band} {cuts : Finset ℕ} {a b : ℕ}
    (ha : a ∈ B.sites) (hb : b ∈ B.sites) (hd : Disjoint B.sites cuts) :
    slots cuts a = slots cuts b := by
  ext q
  simp only [slots, mem_filter]
  by_cases hq : q ∈ cuts
  · have hn : q ∉ B.sites := fun h => disjoint_left.mp hd h hq
    rw [Band.sites, mem_Icc] at ha hb hn
    exact and_congr_right fun _ => by omega
  exact iff_of_false (fun h => hq h.1) (fun h => hq h.1)

/-- The extra exterior data are functions of the public grid slots.
Arbitrary data are permitted at supported positions. -/
def Exterior (p : α → ℕ) (W : Band) (Z : Finset α) (cuts : Finset ℕ)
    (Y add : α → ℕ) (extra : α → E) : Prop :=
  ∀ i j, p i ∈ W.sites → p j ∈ W.sites → i ∉ Z → j ∉ Z →
    slots cuts (p i) = slots cuts (p j) → Y i = Y j ∧ add i = add j ∧ extra i = extra j

/-- Two exceptional thresholds specify the two-sided strip. The other
exterior slots are read from the plain grid. -/
theorem exterior_of_plain {p : α → ℕ} {W : Band} {Z : Finset α}
    {Y add : α → ℕ} {extra : α → E}
    (a b : ℕ) (grid : Finset ℕ)
    (y : Prop → Prop → ℕ) (count : Finset ℕ → ℕ) (key : Finset ℕ → E)
    (hY : ∀ i, p i ∈ W.sites → i ∉ Z → Y i = y (a ≤ p i) (b ≤ p i))
    (hadd : ∀ i, p i ∈ W.sites → i ∉ Z → add i = count (slots grid (p i)))
    (he : ∀ i, p i ∈ W.sites → i ∉ Z → extra i = key (slots grid (p i))) :
    Exterior p W Z (insert a (insert b grid)) Y add extra := by
  intro i j hi hj hni hnj hs
  have same (c : ℕ) (hc : c ∈ insert a (insert b grid)) :
      c ≤ p i ↔ c ≤ p j := by
    have hv := Finset.ext_iff.mp hs c
    simpa only [slots, mem_filter, hc, true_and] using hv
  have hv : slots grid (p i) = slots grid (p j) := by
    ext c
    simp only [slots, mem_filter]
    by_cases hc : c ∈ grid
    · exact and_congr_right fun _ => same c (mem_insert_of_mem (mem_insert_of_mem hc))
    simp [hc]
  rw [hY i hi hni, hY j hj hnj, hadd i hi hni, hadd j hj hnj, he i hi hni, he j hj hnj,
    hv, propext (same a (mem_insert_self _ _)),
    propext (same b (mem_insert_of_mem (mem_insert_self _ _)))]
  exact ⟨rfl, rfl, rfl⟩

def sparseSites (p : α → ℕ) (W : Band) (Z : Finset α) (cuts : Finset ℕ) :=
  (localSet Z p W).image p ∪ cuts

theorem sparseSites_card (p : α → ℕ) (W : Band) (Z : Finset α) (cuts : Finset ℕ) :
    (sparseSites p W Z cuts).card ≤ (localSet Z p W).card + cuts.card :=
  (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)

theorem preserve_relations {p : α → ℕ} {W : Band} {Z : Finset α} {cuts : Finset ℕ}
    {Y add : α → ℕ} {extra : α → E} {u : Node}
    (C : α → ℕ) (tag : α → S) (he : Exterior p W Z cuts Y add extra)
    (hd : Disjoint (nodeBand u).sites (sparseSites p W Z cuts)) :
    common p W C tag u = augmented p W C tag Y add extra u := by
  have hn (i : α) (hi : p i ∈ W.sites) (hu : p i ∈ (nodeBand u).sites) : i ∉ Z :=
    fun hz => disjoint_left.mp hd hu (mem_union_left _
      (mem_image_of_mem _ (mem_filter.mpr ⟨hz, hi⟩)))
  funext i j
  by_cases hi : p i ∈ W.sites ∧ p i ∈ (nodeBand u).sites
  · by_cases hj : p j ∈ W.sites ∧ p j ∈ (nodeBand u).sites
    · have hs := slots_eq hi.2 hj.2 (hd.mono_right (subset_union_right (s₁ :=
        (localSet Z p W).image p) (s₂ := cuts)))
      obtain ⟨hy, hc, hx⟩ := he i j hi.1 hj.1 (hn i hi.1 hi.2) (hn j hj.1 hj.2) hs
      simp [common, augmented, relations, hi, hj, hy, hc, hx]
    simp only [common, augmented, relations, hj, false_and, and_false]
  simp only [common, augmented, relations, hi, false_and]

variable {Q : Type} [DecidableEq Q]

def mergeRequests (U : Finset Node) (data : Node → Relations α)
    (read : Node → Relations α → Finset Q) := U.biUnion fun u => read u (data u)

/-- A new support can be installed on a window for one path per
occupied supported site and one path per exterior boundary. -/
theorem sparse_paths {L P : ℕ} {p : α → ℕ} {W : Band} {Z : Finset α}
    {cuts : Finset ℕ} {Y add : α → ℕ} {extra : α → E}
    (C : α → ℕ) (tag : α → S) (he : Exterior p W Z cuts Y add extra)
    (U : Finset Node) (hL : ∀ u ∈ U, u.1 ≤ L) (read : Node → Relations α → Finset Q)
    (hcost : ∀ u ∈ U, (read u (augmented p W C tag Y add extra u)).card ≤ P)
    (history : List Q) (hpaid : mergeRequests U (common p W C tag) read ⊆ history.toFinset) :
    (fresh history (mergeRequests U (augmented p W C tag Y add extra) read)).length ≤
      ((localSet Z p W).card + cuts.card) * (L + 1) * P := by
  refine (path_requests U (sparseSites p W Z cuts) (common p W C tag)
    (augmented p W C tag Y add extra) read hL
    (fun _ _ h => preserve_relations C tag he h) hcost history hpaid).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (sparseSites_card _ _ _ _))

/-- The same acquisition can instead charge the whole occupied tree,
regardless of the multiplicity of a tie in the support. -/
theorem sparse_whole {L P h r j : ℕ} (hh : 0 < h) (hr : r ≤ h)
    (U : Finset Node) (hL : ∀ u ∈ U, u.1 ≤ L) (data : Node → Relations α)
    (read : Node → Relations α → Finset Q)
    (hcost : ∀ u ∈ U, (read u (data u)).card ≤ P)
    (hn : ∀ u ∈ U, Disjoint (nodeBand u).sites (window h r j).sites → read u (data u) = ∅)
    (history : List Q) :
    (fresh history (mergeRequests U data read)).length ≤ (4 * h) * (L + 1) * P := by
  rw [fresh_length]
  refine (card_le_card sdiff_subset).trans ?_
  exact (tree_install U (window h r j).sites (fun u => read u (data u)) hL hn hcost).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (window_size hh hr j)))

end
end SFM.Repair
