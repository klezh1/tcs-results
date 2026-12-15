module

public import SFM.RestrictionAuditAffinePlan
public import SFM.PriorOracleSize

/-!
# A single finite rational sign menu for every input of a given size

The random seed picks one occurrence in the finite list. In particular
the list and the comparisons are chosen before the real table is given.
No preprocessing or arithmetic-time estimate is asserted here.
-/

@[expose] public section
namespace SFM
open Finset Kernels
open scoped Classical
noncomputable section

namespace ValueTree.Affine

/-- The same value-query guarantee, with explicit finite branching. -/
def Solves (α : Type) [Fintype α] [DecidableEq α] (d : ℕ) : Prop :=
  ∃ (F : Finset (Form (Finset α))) (b : ℕ) (L : List (Plan F (Finset α) d)),
    L.length = 2^b ∧
    (∀ p ∈ L, ∀ x, (ValueTree.run x (tree F p)).1 ≤ d) ∧
    ∀ x : Finset α → ℝ, IsSubmodular x → (2 : ℝ) / 3 ≤ success (L.map (tree F)) x

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}

theorem Solves.value (h : Solves α d) : ValueTree.Solves α d := by
  obtain ⟨F,b,L,hl,_,hx⟩ := h
  exact ⟨b,L.map (tree F),(List.length_map _).trans hl,fun t _ x => depth x t,hx⟩

theorem of_bayes {I J : Type} [Fintype I] [Fintype J] {H : ℕ}
    (M : Menu (Finset α) I J) (hb : Bayes (M.exactProblem IsSubmodular) d H) :
    Solves α d := by
  obtain ⟨k,b,L,_,hl,hx⟩ := sfm_transfer M hb
  refine ⟨stock M (2^k),b,L.map (compile M (2^k) []),(List.length_map _).trans hl,
    fun _ _ x => depth x _,?_⟩
  intro f hf
  rw [same_list]
  let x : {f : Finset α → ℝ // IsSubmodular f} := ⟨f,hf⟩
  have hd := partition M k L x
  have he := hx x
  have h : 2 * L.length ≤ 3 * hits (L.map (ofPlan M (2^k))) f := by
    change 2 * L.length ≤ 3 * hits (L.map (ofPlan M (2^k))) x.val
    omega
  have hp : (0 : ℝ) < L.length := Nat.cast_pos.mpr (by rw [hl]; exact pow_pos (by decide) _)
  rw [success,List.length_map,le_div_iff₀ hp]
  have ha : (2 : ℝ) * L.length ≤ 3 * hits (L.map (ofPlan M (2^k))) f := by exact_mod_cast h
  linarith only [ha]

end ValueTree.Affine

namespace Prior.Control

theorem Sufficient.affine {α : Type} [Fintype α] [DecidableEq α]
    {D : FiniteMenu.Padding.Size (Fintype.card α)} (h : Sufficient D) :
    ValueTree.Affine.Solves α ⌈(Fintype.card α : ℝ)^((2 : ℝ) - 1 / 1000000)⌉₊ := by
  obtain ⟨G,M,hs,hp⟩ := h
  let e := (Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb D.le)
  exact ValueTree.Affine.of_bayes _ (FiniteMenu.Padding.bayes e M.observation
    (prior_bound hs D.depth hp))

theorem eventually_affine
    (h : ∀ {n : ℕ} (D : FiniteMenu.Padding.Size n), D.Large → Sufficient D) :
    ∃ N, ∀ (α : Type) [Fintype α] [DecidableEq α], N ≤ Fintype.card α →
      ValueTree.Affine.Solves α ⌈(Fintype.card α : ℝ)^((2 : ℝ) - 1 / 1000000)⌉₊ := by
  obtain ⟨N,hN⟩ := FiniteMenu.Padding.exists_large
  refine ⟨N,?_⟩
  intro α _ _ hn
  obtain ⟨D,hD⟩ := hN _ hn
  exact (h D hD).affine

end Prior.Control
end
end SFM
