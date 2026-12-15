module

public import SFM.RepairPanels

/-!
# A measured reset on the original table

A reset can combine all deterministic calls into one query batch. The
policy and its call cap are independent of the true input. Geometric
conditions compare directly to the stored layout. The history need
only contain its still relevant addresses.
-/

@[expose] public section
namespace SFM.Repair

open Finset Kernels Budget
open scoped Classical
noncomputable section

variable {α K ι η : Type*} {β : Type} [Fintype α] [DecidableEq β]

/-- Public names include inactive records. An inactive reader returns
the empty set. Large supports do not require a previous record. -/
structure Program (α K ι : Type*) (β : Type) where
  top : ℕ
  pre : Finset β
  atoms : α → Finset β
  offset : Finset β
  nodes : Finset ι
  tree : ι → TreePanel α K (Finset β)
  fields : Finset ι
  field : ι → WindowPanel α K (Finset β)
  periods : Finset ι
  period : ι → WindowPanel α K (Finset β)
  large : Finset ι
  whole : ι → Finset (Finset β)

namespace Program

variable (p : Program α K ι β)

def keep (x : Layout α K) :=
  cuts p.pre p.atoms p.top x ∪
    p.nodes.biUnion (fun i => (p.tree i).reads p.top x) ∪
    p.fields.biUnion (fun i => (p.field i).reads p.top x) ∪
    p.periods.biUnion (fun i => (p.period i).reads p.top x)

def allReads (y : Layout α K) : Finset (Finset β) :=
  {p.offset} ∪ p.keep y ∪ p.large.biUnion p.whole

structure Local (P : ℕ) (u : Reset) (y : Layout α K) : Prop where
  nodes : ∀ i ∈ p.nodes, (p.tree i).Valid p.top y
  depth : ∑ i ∈ p.nodes, (p.tree i).price ≤ P
  fields : ∀ i ∈ p.fields, (p.field i).Valid p.top u.primary y
  base : ∑ i ∈ p.fields, (p.field i).rate ≤ P * u.factor ^ 2
  periods : ∀ i ∈ p.periods, (p.period i).Valid p.top u.sparse y
  sparse : ∑ i ∈ p.periods, (p.period i).rate ≤ P
  large : p.large.card ≤ u.large
  support : ∀ i ∈ p.large, (p.whole i).card ≤ P

variable {P : ℕ} {u : Reset} {x y : Layout α K} {Z : Finset α}
  {C : Finset η} {a b : η → ℕ} {history : List (Finset β)}

/-- A mark can expose many birth labels. Its movement interval is
charged once for the base profiles, individually for the smaller tree
records and the low-period sparse programs. -/
structure Motion (u : Reset) (x y : Layout α K) (Z : Finset α)
    (C : Finset η) (a b : η → ℕ) : Prop where
  fixed : FixedOff x y Z
  moved : Z.card ≤ u.moved
  marks : C.card ≤ u.marks
  step : ∀ i ∈ Z, displacement (x.pos i) (y.pos i) ≤ u.jump
  cover : trace x y Z ⊆ C.biUnion fun i => segment (a i) (b i)
  span : ∀ i ∈ C, displacement (a i) (b i) ≤ u.jump

theorem physical_cost (hl : p.Local P u y) (hm : Motion u x y Z C a b)
    (hp : p.keep x ⊆ history.toFinset) :
    (fresh history (p.allReads y)).length ≤ u.bill P := by
  rw [keep, union_subset_iff, union_subset_iff, union_subset_iff] at hp
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hp
  have hcuts : (fresh history (cuts p.pre p.atoms p.top y)).length ≤
      u.moved * (u.jump + 1) :=
    (fresh_bound h₁).trans ((card_le_card (cuts_subset p.pre p.atoms p.top hm.fixed)).trans
      (card_image_le.trans ((trace_card_le hm.step).trans (Nat.mul_le_mul_right _ hm.moved))))
  have ht := TreePanel.repair hm.fixed hm.step p.nodes p.tree hl.nodes hl.depth h₂
  have hf := WindowPanel.repair hm.fixed C a b hm.cover hm.span p.fields p.field
    hl.fields hl.base h₃
  have hs := WindowPanel.repair hm.fixed Z x.pos y.pos (Subset.refl _) hm.step p.periods
    p.period hl.periods hl.sparse h₄
  have hb := (fresh_card history _).trans ((per_reader hl.support).trans
    (Nat.mul_le_mul_right P hl.large))
  have ho : (fresh history {p.offset}).length ≤ 1 :=
    (fresh_card _ _).trans_eq (card_singleton _)
  have hu : (fresh history (p.keep y)).length ≤
      u.moved * (u.jump + 1) + u.moved * (u.jump + 1) * P +
      u.marks * (u.jump + 5 * u.primary) * (P * u.factor ^ 2) +
      u.moved * (u.jump + 5 * u.sparse) * P := by
    unfold keep
    refine (fresh_union _ _ _).trans (Nat.add_le_add ?_ (hs.trans ?_))
    · refine (fresh_union _ _ _).trans (Nat.add_le_add ?_ (hf.trans ?_))
      · exact (fresh_union _ _ _).trans (Nat.add_le_add hcuts (ht.trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm.moved))))
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm.marks)
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm.moved)
  rw [allReads, Reset.bill]
  refine (fresh_union _ _ _).trans (Nat.add_le_add ?_ hb)
  refine (fresh_union _ _ _).trans ((Nat.add_le_add ho hu).trans_eq ?_)
  simp only [Nat.add_assoc]

theorem reset_policy {Ω Code R A Y : Type} {S : List (Finset β) → Type}
    (M : Problem Ω Code (Finset β) A R Y S) {d H : ℕ}
    (hl : p.Local P u y) (hm : Motion u x y Z C a b)
    (hp : p.keep x ⊆ history.toFinset)
    (k : R → Policy (Finset β) R Y S (extend history (p.allReads y)) d H) :
    ∃ q ≤ u.bill P, ∃ plan : R → Policy (Finset β) R Y S history (d + q) H,
      p.keep y ⊆ (extend history (p.allReads y)).toFinset ∧
      ∀ w : Ω, chance M M.prob w (plan (lastReply M w history)) =
        chance M M.prob w (k (lastReply M w (extend history (p.allReads y)))) := by
  obtain ⟨plan, hp'⟩ := batch M history (p.allReads y) k
  exact ⟨_, p.physical_cost hl hm hp, plan, fun _ hq =>
    extend_contains _ _ (mem_union_left _ (mem_union_right _ hq)), hp'⟩

theorem physical_price {s : Scale} (hl : p.Local P u y) (hm : Motion u x y Z C a b)
    (hp : p.keep x ⊆ history.toFinset) (hb : 1 ≤ P) (ho : 64 * (P : ℝ)^4 ≤ s.p 1)
    (hf : Fits s P u) :
    ((fresh history (p.allReads y)).length : ℝ) ≤ s.p 1 * s.p 24277718 :=
  (Nat.cast_le.mpr (p.physical_cost hl hm hp)).trans (reset_price hb ho hf)

end Program

end
end SFM.Repair
