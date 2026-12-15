module

public import SFM.LiveProgressPlans
public import SFM.SparseReply

/-!
# Query addresses for one sparse strip slot

The address lists are determined by the public plan. A slot contains
all fields for that support, all active periods in a field, and all
occupied windows at those periods. Repeated queries collapse on union.
-/

@[expose] public section
namespace SFM.LiveProgress.Strips
open Finset CenterUpdate Sparse Sparse.Parity
open scoped Classical
noncomputable section

variable {χ γ ι Q : Type} [Fintype χ] [DecidableEq χ]
  [Fintype ι] [DecidableEq ι] [DecidableEq Q] {n : ℕ}
  {G : Geometry χ γ} {lift : ι ↪ χ} {q : ι → ℝ} {a ζ : ℝ}
  {ε : γ → ℝ} {d : γ → ℕ} {v : γ → Sparse.Data χ n}
  (P : Plans G lift q a ε ζ d v) (proj : Finset ι → Q)

def blockStock (k : Entries χ γ n) :=
  univ.biUnion fun i : kinds G a ζ d k =>
    (occupied (activeSet (G.outside k.1) lift) q (height G a ζ d k i) (n^2) i.2).biUnion
      fun u => (P k).addresses i u proj

def slotStock (w : γ) :=
  univ.biUnion fun l : FieldIndex n (Fintype.card χ) => blockStock P proj (w,l)

theorem slotStock_all (k : Entries χ γ n) (i : kinds G a ζ d k) {u : Rows (n^2)}
    (hu : u ∈ occupied (activeSet (G.outside k.1) lift) q (height G a ζ d k i) (n^2) i.2) :
    (P k).addresses i u proj ⊆ slotStock P proj k.1 := by
  intro z hz
  exact mem_biUnion.mpr ⟨k.2,mem_univ _,mem_biUnion.mpr ⟨i,mem_univ _,
    mem_biUnion.mpr ⟨u,hu,hz⟩⟩⟩

theorem blockStock_card (k : Entries χ γ n) {B : ℕ}
    (h : ∀ i : kinds G a ζ d k, factor (precision n) (quarter (d k.1 + k.2.1) i.1) ≤ B) :
    (blockStock P proj k).card ≤
      Fintype.card (kinds G a ζ d k) * (16 * (G.outside k.1)ᶜ.card * B) := by
  apply le_trans card_biUnion_le
  refine le_trans (b := ∑ _ : kinds G a ζ d k, 16 * (G.outside k.1)ᶜ.card * B)
    (sum_le_sum fun i _ => ((P k).all_addresses_card proj i).trans ?_) ?_
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (activeSet_size _ _)) (h i)
  · rw [sum_const,card_univ,smul_eq_mul]

end
end SFM.LiveProgress.Strips
