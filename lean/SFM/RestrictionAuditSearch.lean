module

public import SFM.RestrictionAuditSearchCode
public import SFM.RestrictionAuditAffine

/-!
# Terminating search for a dyadic family of exact oracle plans

For a finite, effectively indexed ground set and an integer query cap,
`search` enumerates and checks codes using only integer and rational
operations. Its existence argument is a proposition, erased from the
computation. The resulting code is certified against every real-valued
submodular table. There is no bound here on the time spent searching.
-/

@[expose] public section
namespace SFM.ValueTree.Affine.Search
open Finset Kernels

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}

def Valid (c : Code α d) : Prop :=
  c.2.2.length = 2^c.2.1 ∧
  (∀ p ∈ c.2.2, ∀ x, (ValueTree.run x (tree c.1 p)).1 ≤ d) ∧
  ∀ x : Finset α → ℝ, IsSubmodular x →
    2 / 3 ≤ success (c.2.2.map (tree c.1)) x

theorem fraction (F : Finset (Form (Finset α))) (L : List (Plan F (Finset α) d)) (b : ℕ)
    (hl : L.length = 2^b) (x : Finset α → ℝ) :
    (2:ℝ) / 3 ≤ success (L.map (tree F)) x ↔ 2 * L.length ≤ 3 * count F (tag F x) L := by
  have hp : (0:ℝ) < L.length := Nat.cast_pos.mpr (hl.symm ▸ pow_pos (by decide) _)
  rw [count_eq,success,List.length_map,div_le_div_iff₀ (by norm_num) hp,mul_comm _ (3:ℝ)]
  exact_mod_cast Iff.rfl

variable [Encodable α]

theorem correct (c : Code α d) : Passes c ↔ Valid c := by
  obtain ⟨F,b,L⟩ := c
  constructor
  · rintro ⟨hl,h⟩
    refine ⟨hl,fun _ _ x => depth x _,fun x hx => (fraction F L b hl x).mpr ?_⟩
    exact h (tag F x) ((test_iff _).mpr ⟨x,(clauses_iff _ _ _).mpr ⟨hx,rfl⟩⟩)
  · rintro ⟨hl,_,h⟩
    refine ⟨hl,fun u hu => ?_⟩
    obtain ⟨x,hx⟩ := (test_iff _).mp hu
    obtain ⟨hs,rfl⟩ := (clauses_iff _ _ _).mp hx
    exact (fraction F L b hl x).mp (h x hs)

theorem attainable : Solves α d ↔ ∃ c : Code α d, Passes c := by
  constructor
  · rintro ⟨F,b,L,h⟩
    exact ⟨⟨F,b,L⟩,(correct _).mpr h⟩
  · rintro ⟨⟨F,b,L⟩,h⟩
    exact ⟨F,b,L,(correct _).mp h⟩

def search (h : Solves α d) : {c : Code α d // Valid c} :=
  letI := enumeration α d
  let e := attainable.mp h
  ⟨Encodable.choose e,(correct _).mp (Encodable.choose_spec e)⟩

theorem findable (h : Solves α d) : Valid (search h).val := (search h).property

end SFM.ValueTree.Affine.Search
