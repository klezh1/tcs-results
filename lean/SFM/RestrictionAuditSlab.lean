module

public import SFM.RestrictionAuditLocal
public import SFM.FilterSample

/-!
# Reading the lifted prices of a full slab

Each atom uses its own true predecessor set and tie rule. We combine
the resulting query trees on the original ground set and give a single
quartic bound in the number of live labels in the slab. The result
carries a supported affine form for every coordinate, with zero on the
complement of the slab.
-/

@[expose] public section
namespace SFM.RestrictionAudit

open Finset Kernels Transfer Slab FiniteMenu Interleave
open scoped Classical
noncomputable section

variable {α β ι σ γ : Type}

def priceCost (A : ι → Finset β) : List ι → ℕ
  | [] => 0
  | i :: l => priceCost A l + (SignOracle.budget (A i).card + 1)

theorem priceCost_atom {m : ℕ} (hm : 1 ≤ m) :
    SignOracle.budget m + 1 ≤ 36 * m ^ 4 := by
  have h1 : m + 1 ≤ 2 * m := by omega
  have h2 : m ^ 2 + 1 ≤ 2 * m ^ 2 := by have := one_le_pow₀ hm (n := 2); omega
  have h3 : 1 ≤ m ^ 3 := one_le_pow₀ hm
  have h4 : 1 ≤ m ^ 4 := one_le_pow₀ hm
  unfold SignOracle.budget
  calc
    _ ≤ 2 * (2 * m) * ((2 * m) * (2 * m ^ 2) + m ^ 3) + m ^ 4 :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1)
        (Nat.add_le_add (Nat.mul_le_mul h1 h2) h3)) h4
    _ = 21 * m ^ 4 := by ring
    _ ≤ 36 * m ^ 4 := Nat.mul_le_mul_right _ (by decide)

theorem priceCost_le [DecidableEq β] (A : ι → Finset β)
    (hn : ∀ i, (A i).Nonempty) {l : List ι}
    (hd : l.Pairwise fun i j => Disjoint (A i) (A j)) :
    priceCost A l ≤ 36 * (cover A l).card ^ 4 := by
  induction l with
  | nil => simp [priceCost]
  | cons i l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hd
    rw [priceCost, Interleave.cover, card_union_of_disjoint (head_disjoint A ha), Nat.add_comm]
    refine (Nat.add_le_add (priceCost_atom (card_pos.mpr (hn i))) (ih hl)).trans ?_
    rw [← Nat.left_distrib]
    exact Nat.mul_le_mul_left _ (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) (by decide))

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [LinearOrder γ]
  (ρ : Labels α β) (r : β ↪ γ) {F : Finset (Form (Finset α))}

theorem interval_prices (A : ι → Finset β) (P : Finset β) (l : List ι)
    (hf : ∀ i ∈ l, Local.family α ↥(A i) ⊆ F) (hz : FiniteMenu.const 0 ∈ F) :
    ∃ t : Local.Tree F (β → ↥F) (priceCost A l),
      ∀ (f : Finset α → ℝ) (h : List (Finset α)), IsSubmodular f →
        let z := SignOracle.finish (observe F) f h t
        (∀ x, (z.2 x).val.Supported z.1) ∧
          ∀ b, IsLift A r (table ρ f) b P l → ∀ x,
            (z.2 x).val.eval f = if x ∈ cover A l then b x else 0 := by
  induction l generalizing P with
  | nil =>
    refine ⟨.output (fun _ => ⟨_, hz⟩), fun f h _ => ⟨fun _ => const_supported _, ?_⟩⟩
    intro b _ x
    simp [SignOracle.finish, Interleave.cover]
  | cons i l ih =>
    obtain ⟨p, hp⟩ := atom_prices ρ r P (A i) (hf i List.mem_cons_self)
    obtain ⟨q, hq⟩ := ih (P ∪ A i) (fun j hj => hf j (List.mem_cons_of_mem _ hj))
    let join (a : ↥(A i) → ↥F) (b : β → ↥F) (x : β) : F :=
      if hx : x ∈ A i then a ⟨x, hx⟩ else b x
    obtain ⟨t, ht⟩ := FilterTail.finish_then (observe F) p (fun a => mapLeaves (join a) q)
    rw [priceCost]
    refine ⟨t, fun f h hsub => ?_⟩
    let a := SignOracle.finish (observe F) f h p
    let u := SignOracle.finish (observe F) f a.1 q
    have ha := hp f h hsub
    obtain ⟨hs, he⟩ := hq f a.1 hsub
    have hout := ht f h
    dsimp only at hout ⊢
    rw [hout, finish_map]
    change (∀ x, (join a.2 u.2 x).val.Supported u.1) ∧ _
    constructor
    · intro x
      by_cases hx : x ∈ A i
      · simp only [join, hx, ↓reduceDIte]
        exact support_mono (ha ⟨x, hx⟩).1 (finish_contains (observe F) f a.1 q)
      · simp only [join, hx, ↓reduceDIte]
        exact hs x
    · intro b hb x
      change (join a.2 u.2 x).val.eval f = _
      rw [IsLift] at hb
      by_cases hx : x ∈ A i
      · simp only [join, hx, ↓reduceDIte, Interleave.cover, mem_union, true_or, ↓reduceIte]
        exact (ha ⟨x, hx⟩).2.trans (hb.1 ⟨x, hx⟩).symm
      · simp only [join, hx, ↓reduceDIte]
        simpa only [Interleave.cover, mem_union, hx, false_or] using he b hb.2 x

variable [Fintype ι] [DecidableEq ι]

theorem slab_prices (D : Layout β ι σ) (s : σ)
    (hf : ∀ i ∈ D.atoms s, Local.family α ↥(D.A i) ⊆ F) (hz : FiniteMenu.const 0 ∈ F) :
    ∃ t : Local.Tree F (β → ↥F) (36 * (D.region s).card ^ 4),
      ∀ (f : Finset α → ℝ) (h : List (Finset α)), IsSubmodular f →
        let z := SignOracle.finish (observe F) f h t
        (∀ x, (z.2 x).val.Supported z.1) ∧
          ∀ b, IsLift D.A r (table ρ f) b (D.start s) (D.atoms s) → ∀ x,
            (z.2 x).val.eval f = if x ∈ D.region s then b x else 0 := by
  obtain ⟨p, hp⟩ := interval_prices ρ r D.A (D.start s) (D.atoms s) hf hz
  have he : priceCost D.A (D.atoms s) ≤ 36 * (D.region s).card ^ 4 :=
    priceCost_le D.A (fun i => ⟨_, D.inside i⟩) (D.region_pairwise s)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨t, ht⟩ := FilterTail.allow_extra (observe F) p e
  rw [he]
  refine ⟨t, fun f h hsub => ?_⟩
  rw [ht]
  exact hp f h hsub

end
end SFM.RestrictionAudit
