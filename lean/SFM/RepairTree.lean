module

public import SFM.RepairWindowCost

/-!
# Dyadic paths, tie events and displaced price records

A level-zero node is a lattice tie. At level d the node with index j
contains the integer points in [j 2^d, (j+1) 2^d). No occupied leaf
is subdivided, even if it contains arbitrarily many labels. Each
traced position requires one node per level and possibly one final
bin record. Empty subtrees may be suppressed.
-/

@[expose] public section
namespace SFM.Repair

open Finset
open scoped Classical
noncomputable section

abbrev Node := ℕ × ℕ

def nodeBand (u : Node) : Band where
  lo := u.2 * 2 ^ u.1
  hi := (u.2 + 1) * 2 ^ u.1 - 1
  ordered := by
    have hp := Nat.two_pow_pos u.1
    rw [Nat.succ_mul]
    omega

theorem mem_nodeBand {u : Node} {t : ℕ} :
    t ∈ (nodeBand u).sites ↔ t / 2 ^ u.1 = u.2 := by
  have hp := Nat.two_pow_pos u.1
  simp only [nodeBand, Band.sites, mem_Icc]
  constructor
  · rintro ⟨ha, hb⟩
    refine Nat.div_eq_of_lt_le ha ?_
    rw [Nat.succ_mul] at hb ⊢
    omega
  · intro h
    have ha := (Nat.le_div_iff_mul_le hp).mp h.ge
    have hb := (Nat.div_lt_iff_lt_mul hp).mp (show t / 2 ^ u.1 < u.2 + 1 by omega)
    exact ⟨ha, by omega⟩

def path (L t : ℕ) : Finset Node :=
  (range (L+1)).image fun d => (d, t / 2 ^ d)

def paths (L : ℕ) (T : Finset ℕ) : Finset Node := T.biUnion (path L)

theorem mem_path {u : Node} {t L : ℕ} :
    u ∈ path L t ↔ u.1 ≤ L ∧ t ∈ (nodeBand u).sites := by
  rw [mem_nodeBand, path, mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨Nat.le_of_lt_succ (mem_range.mp hd), rfl⟩
  · rintro ⟨hu, he⟩
    exact ⟨u.1, mem_range.mpr (Nat.lt_succ_of_le hu), Prod.ext rfl he⟩

theorem paths_card (L : ℕ) (T : Finset ℕ) : (paths L T).card ≤ T.card * (L + 1) := by
  have h (t : ℕ) (_ : t ∈ T) : (path L t).card ≤ L + 1 :=
    card_image_le.trans_eq (card_range _)
  refine card_biUnion_le.trans ?_
  simpa only [nsmul_eq_mul, Nat.cast_id] using sum_le_card_nsmul _ _ _ h

theorem missed_path {u : Node} {T : Finset ℕ} {L : ℕ}
    (hu : u.1 ≤ L) (h : u ∉ paths L T) :
    Disjoint (nodeBand u).sites T :=
  disjoint_left.mpr fun _ ht hT => h (mem_biUnion.mpr ⟨_, hT, mem_path.mpr ⟨hu, ht⟩⟩)

variable {α K A : Type*} {Q : Type} [DecidableEq Q]

/-- Nodes can carry arbitrary data. A sparse set of exceptions forces
a new address batch, with charge only at their ancestors. -/
theorem path_requests {L P : ℕ} (U : Finset Node) (T : Finset ℕ)
    (x y : Node → A) (read : Node → A → Finset Q)
    (hL : ∀ u ∈ U, u.1 ≤ L)
    (hstable : ∀ u ∈ U, Disjoint (nodeBand u).sites T → x u = y u)
    (hcost : ∀ u ∈ U, (read u (y u)).card ≤ P)
    (history : List Q)
    (hpaid : (U.biUnion fun u => read u (x u)) ⊆ history.toFinset) :
    (fresh history (U.biUnion fun u => read u (y u))).length ≤ T.card * (L + 1) * P := by
  refine (changed_addresses U x y read (paths L T)
    (fun u hu hn => hstable u hu (missed_path (hL u hu) hn)) history hpaid).trans ?_
  have hn := sum_le_card_nsmul (U ∩ paths L T) (fun u => (read u (y u)).card) P
    (fun u hu => hcost u (mem_inter.mp hu).1)
  rw [nsmul_eq_mul, Nat.cast_id] at hn
  exact hn.trans (Nat.mul_le_mul_right P
    ((card_le_card inter_subset_right).trans (paths_card L T)))

def treeRequests (U : Finset Node) (top : ℕ) (x : Layout α K)
    (read : Node → (α → Entry K) → Finset Q) : Finset Q :=
  U.biUnion fun u => read u (view top (nodeBand u) x)

theorem tree_repair {L P top : ℕ} {x y : Layout α K} {Z : Finset α}
    (hx : FixedOff x y Z) (U : Finset Node) (hL : ∀ u ∈ U, u.1 ≤ L)
    (ht : ∀ u ∈ U, (nodeBand u).lo ≤ top)
    (read : Node → (α → Entry K) → Finset Q)
    (hcost : ∀ u ∈ U, (read u (view top (nodeBand u) y)).card ≤ P)
    (history : List Q) (hpaid : treeRequests U top x read ⊆ history.toFinset) :
    (fresh history (treeRequests U top y read)).length ≤
      (∑ i ∈ Z, (displacement (x.pos i) (y.pos i) + 1)) * (L + 1) * P := by
  refine (path_requests U (trace x y Z) (fun u => view top (nodeBand u) x)
    (fun u => view top (nodeBand u) y) read hL
    (fun u hu hd => view_eq hx (ht u hu) hd) hcost history hpaid).trans ?_
  exact Nat.mul_le_mul_right P (Nat.mul_le_mul_right _ (trace_card x y Z))

/-- Installation charges every distinct occupied position once per
level. The hypotheses allow a larger potential tree with suppressed
empty nodes, so later versions can activate new positions. -/
theorem tree_install {L P : ℕ} (U : Finset Node) (T : Finset ℕ)
    (read : Node → Finset Q) (hL : ∀ u ∈ U, u.1 ≤ L)
    (hn : ∀ u ∈ U, Disjoint (nodeBand u).sites T → read u = ∅)
    (hc : ∀ u ∈ U, (read u).card ≤ P) :
    (U.biUnion read).card ≤ T.card * (L + 1) * P := by
  have ha : U.biUnion read ⊆ (U ∩ paths L T).biUnion read := by
    intro q hq
    obtain ⟨u, hu, hq⟩ := mem_biUnion.mp hq
    by_cases hm : u ∈ paths L T
    · exact mem_biUnion.mpr ⟨u, mem_inter.mpr ⟨hu, hm⟩, hq⟩
    rw [hn u hu (missed_path (hL u hu) hm)] at hq
    exact False.elim (notMem_empty q hq)
  have hb := sum_le_card_nsmul (U ∩ paths L T) (fun u => (read u).card) P
    (fun u hu => hc u (mem_inter.mp hu).1)
  rw [nsmul_eq_mul, Nat.cast_id] at hb
  exact (card_le_card ha).trans (card_biUnion_le.trans (hb.trans (Nat.mul_le_mul_right P
    ((card_le_card inter_subset_right).trans (paths_card L T)))))

/-- A phase event may change many keys at one position. Charge its
ancestors once, independent of the multiplicity of the tie. -/
theorem tie_event {L P top t : ℕ} {x y : Layout α K}
    (hpos : x.pos = y.pos) (hkey : ∀ i, x.pos i ≠ t → x.key i = y.key i)
    (U : Finset Node) (hL : ∀ u ∈ U, u.1 ≤ L)
    (read : Node → (α → Entry K) → Finset Q)
    (hcost : ∀ u ∈ U, (read u (view top (nodeBand u) y)).card ≤ P)
    (history : List Q) (hpaid : treeRequests U top x read ⊆ history.toFinset) :
    (fresh history (treeRequests U top y read)).length ≤ (L + 1) * P := by
  have hs (u : Node) (_ : u ∈ U) (hd : Disjoint (nodeBand u).sites {t}) :
      view top (nodeBand u) x = view top (nodeBand u) y := by
    funext i
    have he := congrFun hpos i
    by_cases hi : x.pos i = t
    · have hn : x.pos i ∉ (nodeBand u).sites :=
        fun hm => disjoint_left.mp hd hm (mem_singleton.mpr hi)
      rw [Band.sites, mem_Icc] at hn
      simp only [view, ← he, classify]
      split
      · rfl
      · next h =>
        have hh : x.pos i < (nodeBand u).lo := by omega
        simp only [or_true, hh, ite_true]
    simp only [view, ← he, hkey i hi]
  simpa only [card_singleton, one_mul, treeRequests] using
    path_requests U {t} (fun u => view top (nodeBand u) x)
      (fun u => view top (nodeBand u) y) read hL hs hcost history hpaid

end
end SFM.Repair
