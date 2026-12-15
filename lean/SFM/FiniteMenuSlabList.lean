module

public import SFM.FiniteMenuUniversal
public import SFM.FiniteMenuPlan
public import SFM.SlabLocalWinner

/-!
# A single menu for the slab-pair search

Only the physical address type and a cardinality cap enter the list.
The layout, local dimension, rank order, selected pair and witnesses may
all depend on the history, and the list contains every resulting charge.
-/

@[expose] public section
namespace SFM.FiniteMenu.ForSlab

open Finset Kernels Transfer Slab SlabLocal
open scoped Classical
noncomputable section

variable {Q α ι σ : Type} [Fintype Q] {n : ℕ} {F : Finset (Form Q)}

def pool (Q : Type) [Fintype Q] : Finset (Form Q) := listForms entry ∪ listForms amount

def payments (Q : Type) [Fintype Q] (n : ℕ) : Finset (Form Q) :=
  step (totals (pool Q) n) {1}

def list (Q : Type) [Fintype Q] (n : ℕ) : Finset (Form Q) :=
  Local.universal (payments Q n) n ∪ expand (payments Q n) {1, -1} 2

theorem included (hF : list Q n ⊆ F) : Local.universal (payments Q n) n ⊆ F :=
  subset_union_left.trans hF

theorem entry_pool (q : Q) : entry q ∈ pool Q := mem_union_left _ (mem_listForms entry q)

theorem amount_pool (c : Price Q) : amount c ∈ pool Q := mem_union_right _ (mem_listForms amount c)

theorem entry_payments (q : Q) (n : ℕ) : entry q ∈ payments Q n :=
  step_subset _ _ (subset_totals _ _ (entry_pool q))

theorem projected {γ : Type} [Fintype γ] [DecidableEq γ] (hγ : Fintype.card γ ≤ n)
    (hF : list Q n ⊆ F) (φ : Finset γ → Q) (o : Option Q) :
    Projected (SignMenu.menu γ) φ o F where
  signs i := by
    rw [← corrected_offset]
    exact included hF (Local.sign_mem hγ φ _ (fun _ => Local.offset_mem_shifts o _) i)
  num j := j.elim
  den j := j.elim

variable [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  (φ : Finset α → Q) (D : Layout α ι σ) (s : σ) (c : D.region s → Price Q)

theorem region_size (hn : Fintype.card α ≤ n) : Fintype.card (D.region s) ≤ n := by
  rw [Fintype.card_coe]
  exact (card_le_univ _).trans hn

theorem charges_mem (hn : Fintype.card α ≤ n) (W : Finset (D.region s)) :
    charges φ D s c W ∈ payments Q n := by
  apply mem_step (subset_totals _ _ (entry_pool _)) _ (mem_singleton_self _) (mem_singleton_self _)
  exact total_le (fun i => amount_pool (c i)) W ((card_le_univ _).trans (region_size D s hn))

theorem score_mem (hn : Fintype.card α ≤ n) (W : Finset (D.region s)) :
    score φ D s c W ∈ expand (payments Q n) {1,-1} 1 :=
  mem_step (entry_payments _ n) (charges_mem φ D s c hn W) (by simp) (by simp)

theorem compare_mem (hn : Fintype.card α ≤ n) (hF : list Q n ⊆ F)
    (W Z : Finset (D.region s)) :
    (score φ D s c W).combine (score φ D s c Z) 1 (-1) ∈ F :=
  hF (mem_union_right _ (mem_step (score_mem φ D s c hn W)
    (score_mem φ D s c hn Z) (by simp) (by simp)))

end
end SFM.FiniteMenu.ForSlab
