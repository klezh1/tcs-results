module
public import SFM.SparseGuard

/-!
# Persistent names for the coarse safety bits

Small windows need no coding perturbation. They retain the same
list of plain masks, indexed by the fixed fresh list. At a coarse
window the very same names can accommodate every separating bit.
Neither the number of names nor their interpretation on small
windows depends on how many live quotient atoms are present.
-/

@[expose] public section
namespace SFM.Sparse.Board
open Finset BaseField BaseField.Slots Widths Folds
open scoped Classical
noncomputable section

variable {α Y β : Type} [Fintype α] {m N : ℕ} {a δ u R : ℝ} {q : α → ℝ}
  {y : Y → α → ℝ} {s : Budget.Scale}

def code (α Y : Type) [Fintype α] : Option Y → Safe.Index α :=
  if h : ∃ t : Option Y → Safe.Index α, Function.Surjective t then h.choose
  else fun _ => none

theorem code_onto [Fintype Y] (h : Nat.clog 2 (Fintype.card α) ≤ Fintype.card Y) :
    Function.Surjective (code α Y) := by
  have hc : Fintype.card (Safe.Index α) ≤ Fintype.card (Option Y) := by
    rw [Fintype.card_option,Fintype.card_option,Fintype.card_fin]
    exact Nat.add_le_add_right h _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have he : ∃ t : Option Y → Safe.Index α, Function.Surjective t :=
    ⟨Function.invFun e, (Function.leftInverse_invFun e.injective).surjective⟩
  rw [code,dite_eq_left he]
  exact he.choose_spec

def safety (s : Budget.Scale) (R : ℝ) (k : Option Y) : Safe.Index α :=
  if R ≤ s.n ^ ((-1:ℝ)/3) then none else code α Y k

def names (s : Budget.Scale) (R : ℝ) (N : ℕ) (a δ u : ℝ) (q : α → ℝ)
    (k : Option Y) :=
  Safe.fields N (midpoint a δ u) u δ q (safety s R k)

theorem names_tracks (G : Guard N a u) (B : Batch m N a δ u q y)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    Tracks N a (midpoint a δ u) u q (names s R N a δ u q (Y:=Y)) := by
  have h := G.safe B hq
  refine ⟨h.positive,h.low,h.high,?_⟩
  rintro i ⟨k,b⟩
  exact h.scores i (safety s R k,b)

theorem names_zero [Fintype Y] [Fintype β] [DecidableEq β]
    (G : Guard N a u) (e : β → α) (hu : 0 < u) (δ : ℝ) (q : α → ℝ)
    {f : Finset β → ℝ} {g : β → ℝ} (hf : IsSubmodular f) (he : f ∅ = 0)
    (hg : IsBase f g) (hq : lovasz f (q ∘ e) = ∑ i, (q ∘ e) i * g i) :
    CountSort.energy (masks N (midpoint a δ u) u (q ∘ e)
      (fun k : Option Y => names s R N a δ u q k ∘ e)) f g = 0 := by
  have h := G.zero e hu δ q hf he hg hq
  unfold CountSort.energy at h
  have hz := (sum_eq_zero_iff_of_nonneg (fun k _ => residual_nonneg hg _)).mp h
  apply sum_eq_zero
  rintro ⟨⟨k,b⟩,t⟩ _
  exact hz ((safety s R k,b),t) (mem_univ _)

theorem names_small (hr : R ≤ s.n ^ ((-1:ℝ)/3)) (N : ℕ) (a δ u : ℝ) (q : α → ℝ)
    (k : Option Y) (i : α) : names s R N a δ u q k i = q i - δ/2 := by
  simp [names,safety,hr,Safe.fields,Safe.bump,Safe.column]

end
end SFM.Sparse.Board

