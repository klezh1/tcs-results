module

public import SFM.RepairScale

/-!
# First installation

The primary profiles have two different sources of cost. The entire
profile at one fold is shared, including all transition labels. Local
pilots are charged only by the number of distinct occupied sites. This
separates the transition term from the square of the aspect ratio.
-/

@[expose] public section
namespace SFM.Repair

open Finset Widths
open scoped Classical
noncomputable section

variable {α K ι : Type*} {Q : Type} [DecidableEq Q] {P T A top : ℕ}
  {x : Layout α K} {U : Finset ℕ}

namespace WindowPanel

/-- A reader at a given window pays for a bounded amount per occupied
site in addition to the reusable profile G of the entire field. -/
structure Start (top : ℕ) (x : Layout α K) (U : Finset ℕ) (G : Finset Q)
    (w : WindowPanel α K Q) : Prop where
  margin : 2 * w.radius < w.width
  pilots : ∀ j ∈ w.J,
    (w.read j (view top (window w.width w.radius j) x) \ G).card ≤
      (localSet U id (window w.width w.radius j)).card * w.rate

theorem start_cost {w : WindowPanel α K Q} {G : Finset Q} (h : w.Start top x U G) :
    (G ∪ w.reads top x).card ≤ G.card + 2 * U.card * w.rate := by
  let X := fun j => w.read j (view top (window w.width w.radius j) x) \ G
  have hs : G ∪ w.reads top x ⊆ G ∪ w.J.biUnion X := by
    intro z hz
    by_cases he : z ∈ G
    · exact mem_union_left _ he
    obtain ⟨j, hj, hm⟩ := mem_biUnion.mp ((mem_union.mp hz).resolve_left he)
    exact mem_union_right _ (mem_biUnion.mpr ⟨j, hj, mem_sdiff.mpr ⟨hm, he⟩⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans ?_) G.card))
  refine (sum_le_sum h.pilots).trans ?_
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ (sum_localSet w.J h.margin U id)

theorem start_family (I : Finset ι) (W : ι → WindowPanel α K Q) (G : ι → Finset Q)
    (h : ∀ i ∈ I, (W i).Start top x U (G i))
    (hg : ∀ i ∈ I, (G i).card ≤ T) (hi : I.card ≤ P)
    (hr : ∑ i ∈ I, (W i).rate ≤ A) :
    (I.biUnion fun i => G i ∪ (W i).reads top x).card ≤
      P * T + 2 * U.card * A := by
  refine card_biUnion_le.trans ((sum_le_sum (fun i hi => start_cost (h i hi))).trans ?_)
  rw [sum_add_distrib, ← mul_sum]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ hr)
  refine le_trans ?_ (Nat.mul_le_mul_right _ hi)
  simpa only [nsmul_eq_mul, Nat.cast_id] using
    sum_le_card_nsmul I (fun i => (G i).card) T hg

theorem start_no_profile (I : Finset ι) (W : ι → WindowPanel α K Q)
    (h : ∀ i ∈ I, (W i).Start top x U ∅)
    (hr : ∑ i ∈ I, (W i).rate ≤ A) :
    (I.biUnion fun i => (W i).reads top x).card ≤ 2 * U.card * A := by
  simpa only [empty_union, mul_zero, zero_add] using start_family I W (fun _ => ∅) h
    (T := 0) (fun _ _ => by simp) le_rfl hr

end WindowPanel

theorem initial_profile {γ : Type} [Fintype γ] [DecidableEq γ]
    (q φ : γ → ℝ) (proj : Finset γ → Q) (D : Finset γ) (a b : ℝ)
    (hq : (levels q).card ≤ U.card) (ht : D.card ≤ T)
    (hp : ∀ i ∉ D, φ i = a ∨ φ i = b) :
    (primary q φ proj).card ≤ 8 * (2 * U.card + T) + 1 :=
  (primary_card q φ proj).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ ((pair_count q φ D a b hp).trans
      (Nat.add_le_add (Nat.mul_le_mul_left _ hq) ht))) _)

namespace TreePanel

theorem start_family (I : Finset ι) (W : ι → TreePanel α K Q)
    (hw : ∀ i ∈ I, (W i).Valid top x)
    (hn : ∀ i ∈ I, ∀ j ∈ (W i).U, Disjoint (nodeBand j).sites U →
      (W i).read j (view top (nodeBand j) x) = ∅)
    (hr : ∑ i ∈ I, (W i).price ≤ P) :
    (I.biUnion fun i => (W i).reads top x).card ≤ U.card * P := by
  refine card_biUnion_le.trans (le_trans ?_ (Nat.mul_le_mul_left _ hr))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have v := hw i hi
  rw [price, ← Nat.mul_assoc]
  exact tree_install (W i).U U (fun j => (W i).read j (view top (nodeBand j) x))
    v.levels (hn i hi) v.localCost

end TreePanel

namespace Program

variable {β : Type} [Fintype α] [DecidableEq β] (p : Program α K ι β)
  {u : Reset}

def first (x : Layout α K) (G : ι → Finset (Finset β)) :=
  p.allReads x ∪ p.fields.biUnion G

structure Initial (x : Layout α K) (G : ι → Finset (Finset β)) (P T : ℕ) : Prop where
  empty : ∀ i ∈ p.nodes, ∀ j ∈ (p.tree i).U,
    Disjoint (nodeBand j).sites (univ.image x.pos) →
      (p.tree i).read j (view p.top (nodeBand j) x) = ∅
  fields : ∀ i ∈ p.fields, (p.field i).Start p.top x (univ.image x.pos) (G i)
  periods : ∀ i ∈ p.periods, (p.period i).Start p.top x (univ.image x.pos) ∅
  size : p.fields.card ≤ P
  profiles : ∀ i ∈ p.fields, (G i).card ≤ 8 * (2 * (univ.image x.pos).card + T) + 1

def initialBill (Q T A K P : ℕ) :=
  1 + (Q + 1) + Q * P + (P * (8 * (2 * Q + T) + 1) + 2 * Q * (P * A^2)) +
    2 * Q * P + K * P

theorem initial_count (hl : p.Local P u x) {G : ι → Finset (Finset β)}
    (hs : p.Initial x G P T) :
    (p.first x G).card ≤
      initialBill (univ.image x.pos).card T u.factor u.large P := by
  let H := p.fields.biUnion fun i => G i ∪ (p.field i).reads p.top x
  let N := p.nodes.biUnion fun i => (p.tree i).reads p.top x
  let S := p.periods.biUnion fun i => (p.period i).reads p.top x
  have hsub : p.first x G ⊆ {p.offset} ∪ cuts p.pre p.atoms p.top x ∪ N ∪ H ∪ S ∪
      p.large.biUnion p.whole := by
    intro z hz
    simp only [first, allReads, keep, H, N, S, mem_union, mem_biUnion] at *
    rcases hz with ((ho | (((hc | hn) | hb) | hs)) | hl) | hg
    · exact .inl (.inl (.inl (.inl (.inl ho))))
    · exact .inl (.inl (.inl (.inl (.inr hc))))
    · exact .inl (.inl (.inl (.inr hn)))
    · obtain ⟨i, hi, h⟩ := hb
      exact .inl (.inl (.inr ⟨i, hi, .inr h⟩))
    · exact .inl (.inr hs)
    · exact .inr hl
    · obtain ⟨i, hi, h⟩ := hg
      exact .inl (.inl (.inr ⟨i, hi, .inl h⟩))
  have hc := cuts_card p.pre p.atoms p.top x
  have hn := TreePanel.start_family p.nodes p.tree hl.nodes hs.empty hl.depth
  have hf := WindowPanel.start_family p.fields p.field G hs.fields hs.profiles hs.size hl.base
  have hs' := WindowPanel.start_no_profile p.periods p.period hs.periods hl.sparse
  have hb := (per_reader hl.support).trans (Nat.mul_le_mul_right _ hl.large)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ hb))
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ hs')
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ hf)
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ hn)
  exact (card_union_le _ _).trans (Nat.add_le_add (card_singleton _).le hc)

end Program

end
end SFM.Repair
