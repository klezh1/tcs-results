module

public import SFM.RepairBudget

/-!
# Simultaneous repairs on several widths

A family of window or tree programs is indexed by its public names.
Each bound on its readers is local to one new window or one new tree
node. Counts of old or unchanged records are immaterial. The cap on
the combined batch is a sum over the public widths only.
-/

@[expose] public section
namespace SFM.Repair

open Finset
open scoped Classical
noncomputable section

variable {α K ι η : Type*} {Q : Type} [DecidableEq Q] {h : List Q}

theorem fresh_card (h : List Q) (A : Finset Q) : (fresh h A).length ≤ A.card := by
  rw [fresh_length]
  exact card_le_card sdiff_subset

theorem fresh_union (h : List Q) (A B : Finset Q) :
    (fresh h (A ∪ B)).length ≤ (fresh h A).length + (fresh h B).length := by
  rw [fresh_length, fresh_length, fresh_length, union_sdiff_distrib]
  exact card_union_le _ _

theorem fresh_biUnion (h : List Q) (I : Finset ι) (A : ι → Finset Q) :
    (fresh h (I.biUnion A)).length ≤ ∑ i ∈ I, (fresh h (A i)).length := by
  have he : (I.biUnion A) \ h.toFinset = I.biUnion fun i => A i \ h.toFinset := by
    ext q
    simp only [mem_sdiff, mem_biUnion]
    exact ⟨fun ⟨⟨i, hi, hi'⟩, hn⟩ => ⟨i, hi, hi', hn⟩,
      fun ⟨i, hi, hi', hn⟩ => ⟨⟨i, hi, hi'⟩, hn⟩⟩
  simp only [fresh_length, he]
  exact card_biUnion_le

theorem per_reader {I : Finset ι} {A : ι → Finset Q} {P : ℕ}
    (hA : ∀ i ∈ I, (A i).card ≤ P) : (I.biUnion A).card ≤ I.card * P := by
  refine card_biUnion_le.trans ?_
  simpa only [nsmul_eq_mul, Nat.cast_id] using
    sum_le_card_nsmul I (fun i => (A i).card) P hA

theorem biUnion_paid {I : Finset ι} {A : ι → Finset Q}
    (hp : I.biUnion A ⊆ h.toFinset) {i : ι} (hi : i ∈ I) : A i ⊆ h.toFinset :=
  (subset_biUnion_of_mem A hi).trans hp

structure WindowPanel (α K : Type*) (Q : Type) where
  J : Finset ℕ
  width : ℕ
  radius : ℕ
  rate : ℕ
  read : ℕ → (α → Entry K) → Finset Q

namespace WindowPanel

def reads (top : ℕ) (x : Layout α K) (w : WindowPanel α K Q) :=
  requests w.J w.width w.radius top x w.read

structure Valid (top H : ℕ) (y : Layout α K) (w : WindowPanel α K Q) : Prop where
  positive : 0 < w.width
  small : w.width ≤ H
  margin : w.radius ≤ w.width
  fits : ∀ j ∈ w.J, (window w.width w.radius j).lo ≤ top
  localCost : ∀ j ∈ w.J,
    (w.read j (view top (window w.width w.radius j) y)).card ≤ w.width * w.rate

variable {x y : Layout α K} {Z : Finset α} {top H D P : ℕ}

theorem repair (hx : FixedOff x y Z) (C : Finset η) (a b : η → ℕ)
    (hc : trace x y Z ⊆ C.biUnion fun i => segment (a i) (b i))
    (hd : ∀ i ∈ C, displacement (a i) (b i) ≤ D)
    (I : Finset ι) (W : ι → WindowPanel α K Q)
    (hw : ∀ i ∈ I, (W i).Valid top H y)
    (hr : ∑ i ∈ I, (W i).rate ≤ P)
    (hp : I.biUnion (fun i => (W i).reads top x) ⊆ h.toFinset) :
    (fresh h (I.biUnion (fun i => (W i).reads top y))).length ≤
      C.card * (D + 5 * H) * P := by
  refine (fresh_biUnion _ _ _).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left (C.card * (D + 5 * H)) hr)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have v := hw i hi
  refine (windows_repair v.positive v.margin hx v.fits C a b hc hd (W i).read v.localCost h
    (biUnion_paid hp hi)).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ v.small) D))

end WindowPanel

structure TreePanel (α K : Type*) (Q : Type) where
  U : Finset Node
  depth : ℕ
  rate : ℕ
  read : Node → (α → Entry K) → Finset Q

namespace TreePanel

def reads (top : ℕ) (x : Layout α K) (w : TreePanel α K Q) :=
  treeRequests w.U top x w.read

def price (w : TreePanel α K Q) := (w.depth + 1) * w.rate

structure Valid (top : ℕ) (y : Layout α K) (w : TreePanel α K Q) : Prop where
  levels : ∀ u ∈ w.U, u.1 ≤ w.depth
  fits : ∀ u ∈ w.U, (nodeBand u).lo ≤ top
  localCost : ∀ u ∈ w.U, (w.read u (view top (nodeBand u) y)).card ≤ w.rate

variable {x y : Layout α K} {Z : Finset α} {top D P : ℕ}

theorem repair (hx : FixedOff x y Z)
    (hd : ∀ i ∈ Z, displacement (x.pos i) (y.pos i) ≤ D)
    (I : Finset ι) (W : ι → TreePanel α K Q)
    (hw : ∀ i ∈ I, (W i).Valid top y)
    (hr : ∑ i ∈ I, (W i).price ≤ P)
    (hp : I.biUnion (fun i => (W i).reads top x) ⊆ h.toFinset) :
    (fresh h (I.biUnion (fun i => (W i).reads top y))).length ≤
      Z.card * (D + 1) * P := by
  have hsum : ∑ i ∈ Z, (displacement (x.pos i) (y.pos i) + 1) ≤ Z.card * (D + 1) := by
    simpa only [nsmul_eq_mul, Nat.cast_id] using
      sum_le_card_nsmul Z (fun i => displacement (x.pos i) (y.pos i) + 1) (D + 1)
        (fun i hi => Nat.add_le_add_right (hd i hi) 1)
  refine (fresh_biUnion _ _ _).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left (Z.card * (D + 1)) hr)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have v := hw i hi
  refine (tree_repair hx (W i).U v.levels v.fits (W i).read v.localCost h
    (biUnion_paid hp hi)).trans ?_
  rw [price, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsum)

end TreePanel

end
end SFM.Repair
